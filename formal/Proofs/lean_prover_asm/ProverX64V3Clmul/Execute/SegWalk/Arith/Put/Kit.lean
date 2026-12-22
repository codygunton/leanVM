module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Glue
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Eval
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Slot
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.SetOver
public import ProverAsm.Runtime.LibcWitness.Pool

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: the steps' kit

What the steps from one cut to the next share:

- ranges: `mapped_sub`, `noWrap_sub`, `apart_sub` (a sub-range of a range), `base2` (a cut's third
  region's base);
- `stepped_keep`: `Stepped` across a walk that wrote nothing;
- `blocks_out`: a block of the tables after a step is the callees' outer memory or was not data
  memory at the entry; `out_pgt`: the page table's bytes are not;
- `fresh3`: a cut's third region, new;
- `overCell_in`: an overlay bucket's cell lies in the overlay's block;
- `Gh.of_eq`: the kept ghosts carried over;
- `own_iff`: the own test in numbers; `putFr_in`: the piece's frame ranges lie in the frame;
- `panic_leaf`: a leaf at the bounds panic reaches a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-! ## Ranges -/

/-- `n` mapped bytes from `a + o`, inside `N` mapped bytes from `a`. -/
theorem mapped_sub {d : DataMem} {a : BitVec 64} {N o n : Nat} (h : Mapped d a N) (hk : o + n ≤ N) :
    Mapped d (a + BitVec.ofNat 64 o) n := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem noWrap_sub {a : BitVec 64} {N o n : Nat} (h : NoWrap a N) (hk : o + n ≤ N) (hn : 0 < n) :
    NoWrap (a + BitVec.ofNat 64 o) n := by
  unfold NoWrap at h ⊢
  rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by have := a.isLt; omega)]
  omega

theorem apart_sub {a c : BitVec 64} {N o n M : Nat} (hnw : NoWrap a N) (hk : o + n ≤ N)
    (hn : 0 < n) (h : Apart a N c M) : Apart (a + BitVec.ofNat 64 o) n c M := by
  unfold NoWrap at hnw
  unfold Apart at h ⊢
  rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by have := a.isLt; omega)]
  omega

/-- A byte at `a + i`, `i < n`, inside the range from `a`. -/
theorem inRange_add {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) :=
  inRange_off0 hi

/-- A byte of the `n` bytes from `a + o` is one of the `N` from `a`. -/
theorem inRange_sub {a p : BitVec 64} {N o n : Nat} (hnw : NoWrap a N) (hk : o + n ≤ N)
    (hp : InRange (a + BitVec.ofNat 64 o) n p) : InRange a N p :=
  inRange_of_off hnw hk hp

variable [Host] {k : Nat} {X : PCtx}

/-- **A cut's third region's base**, its ghost `j`. -/
theorem base2 {B : Cut2} {j n : Nat} (hrs : B.rs = rs ++ [(j, n)]) {g : Nat → BitVec 64}
    {d : MachineData} : (B.envAt k g d).base 2 = g j :=
  Env.base_eq (n := n) (by rw [regions_rs (k := k) hrs]; rfl)

/-- A cut's regions over the frame and the segment, then `rest`, as numbers. -/
theorem regions_eq {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rs ++ rest)
    {g : Nat → BitVec 64} (hg : Gh X g) {d : MachineData} :
    (B.envAt k g d).regions =
      (X.c.R - 8#64, 2808) :: (X.c.sa, 272) :: rest.map fun p ↦ (g p.1, p.2) := by
  rw [regions_rs (k := k) hrs, hg.base, hg.sa]

/-! ## The machine across a walk -/

/-- **`Stepped` across a walk that wrote nothing**, RSP `R` before. -/
theorem stepped_keep (H : PPre X) {fr : List (Nat × Nat)} {s' : SegMem GPow}
    {Q Q' : SegHdrs → Prop} {d1 d2 : MachineData} (hst : Stepped X fr s' Q d1)
    (hr : rspOf d1 = X.c.R) (hk : Kept d1.dmem d2.dmem)
    (hw : ∀ p, d2.dmem.get? p = d1.dmem.get? p) (ho : s'.seg.own = X.s.seg.own)
    (hq : ∀ h, Q h → Q' h) : Stepped X fr s' Q' d2 :=
  stepped_write H hst hr hk (Y := fun _ ↦ False) (fun p _ ↦ hw p) (fun _ h ↦ h.elim)
    (fun _ _ _ hs hq' ↦ ⟨hs.held.agree hk fun p _ ↦ hw p, hq _ hq'⟩) rfl ho

/-- A walk that wrote nothing: memory as it was. -/
theorem same_of_nil {A : Cut2} {g : Nat → BitVec 64} {d d' : MachineData} {S : SState}
    (hwf : (A.envAt k g d).WFRo) (hm : Match (A.envAt k g d) S d')
    (hw : writesWithin S [] = true) : ∀ p, d'.dmem.get? p = d.dmem.get? p := fun p ↦
  hm.sameOutside_within hwf hw p fun ⟨_, hq, _⟩ ↦ by cases hq

/-- **A block of the tables after a step from the entry**: the callees' outer memory, or not data
memory at the entry. -/
theorem blocks_out {W : BitVec 64 → Prop} {σ2 : RtState} {h2 : SegHdrs} {s' : SegMem GPow}
    {tb2 : Option GPowHdr} {d : MachineData}
    (hs : SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh
      X.tb1 W σ2 h2 s' tb2 X.m d) {p : BitVec 64} (hp : InRegions h2.blocks p) :
    Out (pctx X) p ∨ X.m.dmem.get? p = none := by
  obtain ⟨b, hb, hpb⟩ := hp
  rcases hs.handed b hb with h | hd
  · exact .inl (.inr (.inr (.inl ⟨b, h, hpb⟩)))
  · rcases (handed_byte hd hpb).1 with h | h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)
    · exact .inl (.inr (.inr (.inl h)))

/-- **The page table's bytes are not the callees' outer memory.** -/
theorem out_pgt (H : PPre X) : ∀ i < 8 * X.c.n, ¬ Out (pctx X) (X.c.pgt + BitVec.ofNat 64 i) := by
  have Hf := hframe H
  have hmem : (X.c.pgt, 8 * X.c.n) ∈
      segRegions X.c.sa X.c.ga X.c.pgt X.c.n X.c.pg X.h1 X.c.gh X.s.mem.g := by
    simp [segRegions]
  exact FrameAddress.not_out Hf (H.on.held.disj.1 _ hmem)
    (fun i hi ho ↦ H.on.held.notOwned _ ⟨_, hmem, inRange_off0 hi⟩ ho)
    (FrameAddress.below_of_window Hf (H.on.stack _ hmem))
    (fun r hr ↦ (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1
      H.on.held.disj.2).2).2).1 r (List.mem_append_left _ hr))
    (fun r hr ↦ H.on.held.offTable r (by rw [List.mem_singleton.1 hr]; exact hmem))

/-- **A cut's third region new**: the frame, the segment, then `(g j, n)`, data memory, not
wrapping, apart from both; the callees' outer memory or not data memory at the entry if born, not
outer memory else. -/
theorem fresh3 {B : Cut2} {j n : Nat} (hrs : B.rs = rs ++ [(j, n)]) {g' : Nat → BitVec 64}
    (hg : Gh X g') {d : MachineData} (hmap : Mapped d.dmem (g' j) n) (hnw : NoWrap (g' j) n)
    (hF : Apart (g' j) n (X.c.R - 8#64) 2808) (hS : Apart (g' j) n X.c.sa 272)
    (hnb : 2 ∉ B.born → ∀ i < n, ¬ Out (pctx X) (g' j + BitVec.ofNat 64 i))
    (hb : 2 ∈ B.born → ∀ i < n, Out (pctx X) (g' j + BitVec.ofNat 64 i) ∨
      X.m.dmem.get? (g' j + BitVec.ofNat 64 i) = none) :
    Fresh2 X.m d (Out (pctx X)) B g' 2 := by
  have hreg : B.regions g' = [(X.c.R - 8#64, 2808), (X.c.sa, 272), (g' j, n)] := by
    have := regions_eq (k := 0) (B := B) hrs hg (d := d)
    exact this
  intro r hr b' n' hb'
  rw [hreg] at hb'
  rcases r with _ | _ | _ | r
  · omega
  · omega
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨hmap, hnw, fun r2 b2 n2 hne h2 _ ↦ ?_, hnb, hb⟩
    rw [hreg] at h2
    rcases r2 with _ | _ | _ | r2
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact hF
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact hS
    · exact absurd rfl hne
    · simp at h2
  · simp at hb'

/-- **An overlay bucket's cell lies in the overlay's block**: bucket `i` full, its 32 bytes from
`8` are the block's from `o`. -/
theorem overCell_in {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs} {s : SegMem GPow}
    {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr}
    (H : SegHeld σ d sa h s pg pgt ga n gh tb) {i : Nat} (hi : i ≤ h.x.over.mask)
    (hf : (h.x.over.ctrl i).toNat < 0x80) :
    ∃ b ∈ h.blocks, ∃ o, o + 32 ≤ b.2 ∧ bucketAt h.x.overCtrl i + 8#64 = b.1 + BitVec.ofNat 64 o := by
  obtain ⟨g, _, hgm, _, hgc, _, _, mp, hrep, _⟩ := H.full.overGen
  have hm0 : h.x.over.mask ≠ 0 := fun h0 ↦ by
    have e := (hrep.empty (by rw [hgm]; exact h0)).2.2 i (by omega)
    rw [hgc] at e
    rw [e] at hf
    exact absurd hf (by decide)
  have hblk : overBlock h = [(h.x.overCtrl - BitVec.ofNat 64 (48 * (h.x.over.mask + 1)),
      48 * (h.x.over.mask + 1) + h.x.over.mask + 1 + 16)] := block_of_dvd (by decide) hm0
  refine ⟨(h.x.overCtrl - BitVec.ofNat 64 (48 * (h.x.over.mask + 1)),
      48 * (h.x.over.mask + 1) + h.x.over.mask + 1 + 16), ?_, 48 * (h.x.over.mask - i) + 8,
    by dsimp only; omega, bucket_off hi 8⟩
  rw [blocks_over h, hblk]
  simp

omit [Host] in
/-- **The kept ghosts carried over**: ghosts equal to `g`'s at the kept ones. -/
theorem Gh.of_eq {g g' : Nat → BitVec 64} (hg : Gh X g) (he : ∀ j ∈ keptGh, g' j = g j) :
    Gh X g' :=
  ⟨(he 17 (by decide)).trans hg.base, (he 20 (by decide)).trans hg.sa,
    (he 30 (by decide)).trans hg.v0, (he 31 (by decide)).trans hg.v1,
    (he 32 (by decide)).trans hg.v2, (he 33 (by decide)).trans hg.t,
    (he 40 (by decide)).trans hg.own0, (he 41 (by decide)).trans hg.own1,
    (he 42 (by decide)).trans hg.own2, (he 43 (by decide)).trans hg.own3,
    (he 44 (by decide)).trans hg.used, (he 45 (by decide)).trans hg.pgt,
    (he 46 (by decide)).trans hg.n⟩

omit [Host] in
/-- **The own test** in numbers. -/
theorem own_iff {s : SegMem GPow} {c : Nat} : s.own c = true ↔
    (s.seg.own.1.1 ≤ c ∧ c < s.seg.own.1.2) ∨ (s.seg.own.2.1 ≤ c ∧ c < s.seg.own.2.2) := by
  simp [SegMem.own, ProverAsm.Model.Segments.inRange]

omit [Host] in
theorem own_false {s : SegMem GPow} {c : Nat} (h1 : ¬ (s.seg.own.1.1 ≤ c ∧ c < s.seg.own.1.2))
    (h2 : ¬ (s.seg.own.2.1 ≤ c ∧ c < s.seg.own.2.2)) : s.own c = false := by
  cases h : s.own c
  · rfl
  · exact absurd (own_iff.1 h) (by tauto)

/-- **The piece's frame ranges lie in the frame.** -/
theorem putFr_in (H : PPre X) : FrIn X putFr := by
  unfold FrIn
  intro q hq p hp
  simp only [putFr, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (FrameAddress.frame_sub (hframe H) (j := 40) (n := 16) (by decide) (by decide)
      (by decide)).2.2 p hp
  · exact (FrameAddress.frame_sub (hframe H) (j := 2056) (n := 24) (by decide) (by decide)
      (by decide)).2.2 p hp

/-- The own ranges' bounds are `u32`s. -/
theorem own_lt (H : PPre X) : X.s.seg.own.1.1 < 2 ^ 32 ∧ X.s.seg.own.1.2 < 2 ^ 32 ∧
    X.s.seg.own.2.1 < 2 ^ 32 ∧ X.s.seg.own.2.2 < 2 ^ 32 := by
  have hS := H.on.held.full.seg.own
  have e : (256 : Nat) ^ 4 = 2 ^ 32 := by norm_num
  exact ⟨e ▸ FrameAddress.wordAt_lt hS.1, e ▸ FrameAddress.wordAt_lt hS.2.1,
    e ▸ FrameAddress.wordAt_lt hS.2.2.1, e ▸ FrameAddress.wordAt_lt hS.2.2.2⟩

/-- **A leaf at a cut whose writes may also reach outer memory** (a born region the target drops):
`At2.next` with the bytes covered by the target's dirty ranges, the outer memory or what was not
data memory at the entry. -/
theorem at2_nextO {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S : SState} (hA : At2 k m0 8 Out H A P g st)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p S lim = true)
    (hfr : Fresh2 m0 st'.data Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ H g a →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a ∨
        H' (gOf σ (A.envAt k g st.data)) a ∨ Out a ∨ Unm m0 a)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 8 Out H' B P' (gOf σ (A.envAt k g st.data)) st' := by
  have h := hA.next (H' := fun g a ↦ H' g a ∨ Out a ∨ Unm m0 a) hm hpc hok hfr hal hbd hcov hP
  refine { h with frame := h.frame.mono fun a ha ↦ ?_ }
  rcases ha with h1 | (h1 | h1 | h1) | h1 | h1
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr h1))
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr h1))

/-- **A born region's bytes**: the callees' outer memory, or not data memory at the entry. -/
theorem born_out {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.m 8 (Out (pctx X)) NoH B P g st) {r : Nat} (hr : r ∈ B.born)
    {b : BitVec 64} {n : Nat} (hb : (B.envAt k g st.data).regions[r]? = some (b, n))
    {a : BitVec 64} (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat < b.toNat + n) :
    Out (pctx X) a ∨ Unm X.m a := by
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  rcases hA.born r hr b n hb i hi with h | h
  · exact .inl h
  · exact .inr (by unfold Unm; rw [h]; rfl)

/-- **A leaf at the bounds panic** (9665), RSP `R`: a stop entry. -/
theorem panic_leaf (hp : Placed code k) (H : PPre X) {B : Cut2} {rest : List (Nat × Nat)}
    (hrs : B.rs = rs ++ rest) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.m 8 (Out (pctx X)) NoH B P g st) (hg : Gh X g)
    {S : SState} (hrsp : S.reg .rsp = some (.ptr 0 8)) {st' : MachineState}
    (hm : Match (B.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + 9665))
    {R' : MachineState → Prop} (hR : ∀ st, AtStop st → R' st) :
    Eventually (step1 Host.exe) R' st' := by
  have hr : rspOf st'.data = X.c.R := by
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = X.c.R
    rw [(base_rs (k := k) hrs).1, hg.base]
    exact BitVec.sub_add_cancel _ _
  have hk : Kept X.m.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hmF : Mapped X.m.dmem (X.c.R - 8#64) 2808 := H.frame.mapped
  have hnwF : NoWrap (X.c.R - 8#64) 2808 := H.frame.noWrap
  cases st' with
  | mk d' pc' =>
    dsimp only at hpc hr hk
    subst hpc
    refine (stop898 hp (m := d') (by rw [hr]; exact fun i hi ↦ hk _ (hmF i (by omega)))
      (by rw [hr]; unfold NoWrap at hnwF ⊢; omega)).mono fun _ h ↦ hR _ h

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
