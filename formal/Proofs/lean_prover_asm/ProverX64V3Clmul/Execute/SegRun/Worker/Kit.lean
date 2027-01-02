module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Facts
public import ProverX64V3Clmul.Execute.SegRun.Worker.RunIn

/-!
# The segment worker (x86-64): the steps' kit

What every step of a segment (`Worker.Facts`) uses:

- `BaseG`, `base_of`: the entry's regions' ghosts at a cut (the frame, the environment's word, the
  GOT slots, `emptyTable`), kept by an edge that does not give them (`BaseG.keep`, `Ghosts.keep`,
  `gOf_keep`);
- `seg_regions`, `seg_clean`: a cut's first fifteen regions are the head's, each clean and none of
  it outer memory;
- `stop_at`, `stop_leaf`, `stop_call`: a walk's leaf at a stop entry's call (`stopCalls`) reaches
  the stop;
- `own_facts`, `foot_facts`: the segment's own cells and the done segments' footprint are data
  memory, not the runtime's, off the stack;
- `Mid.of_between`, `Mid.keep`, `Mid.leaf`, `Mid.call`: `Mid` at the head, after writes the
  runtime allows, after a leaf that writes the frame, after a call into the runtime;
- `Mid.read`, `Mid.word`, `load_of`: what the worker reads is as at the entry;
- `CallEff.mono`, `callEff_seg`: a call into the runtime from a cut whose regions are clean is a
  `CallEff`;
- `μ_lt`: a later phase of the same segment has a lower measure.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (emptyTableLabel emptyGroupLabel)
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

@[expose] public section

variable {T : Type}

/-- **The entry's regions' ghosts** at a cut: the frame, the environment's word, the GOT slots of
`malloc`, `calloc`, `memcpy` and `free`, `emptyTable`. -/
structure BaseG [Host] (c : Call T) (g : Nat → BitVec 64) : Prop where
  g17 : g 17 = c.fr.base
  rdi : g Reg64.rdi.idx = c.E.env
  g18 : g 18 = gotAddr "malloc"
  g19 : g 19 = gotAddr "calloc"
  g20 : g 20 = gotAddr "memcpy"
  g21 : g 21 = gotAddr "free"
  g22 : g 22 = addrOf emptyTableLabel

/-- The ghosts of `BaseG` and `Ghosts`. -/
def keepIdx : List Nat :=
  [17, Reg64.rdi.idx, 18, 19, 20, 21, 22, 26, 120, 23, 24, 25, 27, 33, 35, 36, 28, 29, 32, 34, 37,
    30, 31, 38]

/-- `σ` gives none of `keepIdx` a new value. -/
def KeepsG (σ : List (Nat × Sym)) : Bool :=
  keepIdx.all fun j ↦ match σ.lookup j with
    | none => true
    | some (.var i) => i == j
    | some _ => false

end

public section

variable {T : Type}

/-! ## Ghosts an edge keeps -/

section
variable [Host] {c : Call T}

theorem BaseG.keep {g g' : Nat → BitVec 64} (h : BaseG c g) (hk : ∀ j ∈ keepIdx, g' j = g j) :
    BaseG c g' where
  g17 := by rw [hk 17 (by decide)]; exact h.g17
  rdi := by rw [hk _ (by decide)]; exact h.rdi
  g18 := by rw [hk 18 (by decide)]; exact h.g18
  g19 := by rw [hk 19 (by decide)]; exact h.g19
  g20 := by rw [hk 20 (by decide)]; exact h.g20
  g21 := by rw [hk 21 (by decide)]; exact h.g21
  g22 := by rw [hk 22 (by decide)]; exact h.g22

omit [Host] in
theorem Ghosts.keep {g g' : Nat → BitVec 64} {cc : Nat} (h : Ghosts c g cc)
    (hk : ∀ j ∈ keepIdx, g' j = g j) : Ghosts c g' cc where
  c26 := by rw [hk 26 (by decide)]; exact h.c26
  mc := by rw [hk 120 (by decide)]; exact h.mc
  dc := by rw [hk 23 (by decide)]; exact h.dc
  pr := by rw [hk 24 (by decide)]; exact h.pr
  bw := by rw [hk 25 (by decide)]; exact h.bw
  op := by rw [hk 27 (by decide)]; exact h.op
  plo := by rw [hk 33 (by decide)]; exact h.plo
  sv := by rw [hk 35 (by decide)]; exact h.sv
  cv := by rw [hk 36 (by decide)]; exact h.cv
  bp := by rw [hk 28 (by decide)]; exact h.bp
  len := by rw [hk 29 (by decide)]; exact h.len
  pv := by rw [hk 32 (by decide)]; exact h.pv
  ga := by rw [hk 34 (by decide)]; exact h.ga
  pl := by rw [hk 37 (by decide)]; exact h.pl
  a := by rw [hk 30 (by decide)]; exact h.a
  b := by rw [hk 31 (by decide)]; exact h.b
  base := by rw [hk 38 (by decide)]; exact h.base

/-- **An edge's ghosts keep `keepIdx`** when `σ` gives none of them a new value. -/
theorem gOf_keep {σ : List (Nat × Sym)} (h : KeepsG σ = true) (env : Env) :
    ∀ j ∈ keepIdx, gOf σ env j = env.vars j := by
  intro j hj
  have hj' := List.all_eq_true.mp h j hj
  simp only [gOf, sv]
  split at hj'
  · rename_i hl; rw [hl]; rfl
  · rename_i i hl
    rw [hl, (beq_iff_eq.mp hj')]
    rfl
  · exact absurd hj' (by decide)

/-- **A call's ghosts keep `keepIdx`** when neither its results nor `σ` give them. -/
theorem gC_keep {σ : List (Nat × Sym)} (h : KeepsG σ = true) {res : List (Reg64 × Nat)}
    (hres : res.all (fun q ↦ !keepIdx.contains q.2) = true) (env : Env) (d : MachineData) :
    ∀ j ∈ keepIdx, gC σ res [] env d j = env.vars j := by
  intro j hj
  have hn : res.find? (fun q ↦ q.2 == j) = none := List.find?_eq_none.mpr fun q hq he ↦ by
    have := List.all_eq_true.mp hres q hq
    rw [beq_iff_eq.mp he] at this
    have hc : keepIdx.contains j = true := by simpa using hj
    rw [hc] at this
    exact absurd this (by decide)
  simp only [gC, hn, List.find?_nil]
  exact gOf_keep h env j hj

end

/-! ## The regions -/

theorem seg_regions {B : Cut2} (hrs : B.rs.take 15 = entryRs ++ envRs) (g : Nat → BitVec 64)
    {r : Nat} (hr : r < 15) : (B.regions g)[r]? = (head0.regions g)[r]? := by
  rw [Cut.regions_get, Cut.regions_get, ← List.getElem?_take_of_lt hr, hrs]
  rfl

section
variable [Host] {k : Nat} {c : Call T}

/-- **The base ghosts** at a worker's cut: its first regions the entry's, its labels the GOT
slots' and `emptyTable`'s. -/
theorem base_of {B : Cut2} (hrs : B.rs.take 7 = entryRs) (hlab : B.labels = gotLs)
    (he : c.Entry) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out H B P g st) : BaseG c g := by
  have hreg : ∀ r, r < 7 → (B.envAt k g st.data).regions[r]? =
      ([(g 17, frameSize + 8), (g Reg64.rdi.idx, 8), (g 18, 8), (g 19, 8), (g 20, 8), (g 21, 8),
        (g 22, 32)] : List _)[r]? := fun r hr ↦ by
    show (B.regions g)[r]? = _
    rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hrs]
    rcases r with _ | _ | _ | _ | _ | _ | _ | r <;> rfl
  have hl : ∀ l r, gotLs.lookup l = some r →
      (B.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec :=
    fun l r h ↦ hA.m.labels l r (by simp only [Cut2.S, init, hlab]; exact h)
  have lab : ∀ l r (n : Nat), gotLs.lookup l = some r → r < 7 → ∀ x : BitVec 64,
      ([(g 17, frameSize + 8), (g Reg64.rdi.idx, 8), (g 18, 8), (g 19, 8), (g 20, 8), (g 21, 8),
        (g 22, 32)] : List _)[r]? = some (x, n) → x = (Kraken.Labels.label! l).toBitVec :=
    fun l r n h hr x hx ↦ by
      have := hl l r h
      rwa [Env.base_eq (by rw [hreg r hr]; exact hx)] at this
  refine ⟨hA.fixed.base_eq, (hA.fixed.regs .rdi).trans he.envReg, ?_, ?_, ?_, ?_, ?_⟩
  · exact lab _ 2 8 rfl (by decide) _ rfl
  · exact lab _ 3 8 rfl (by decide) _ rfl
  · exact lab _ 4 8 rfl (by decide) _ rfl
  · exact lab _ 5 8 rfl (by decide) _ rfl
  · exact lab _ 6 32 rfl (by decide) _ rfl

end

section
variable [Host] {c : Call T}

/-- **The head's regions are clean**, none of their bytes outer memory: the entry's (the frame,
the environment's word, the GOT slots, `emptyTable`) and the closures' (windows of the read
areas). -/
theorem seg_clean (he : c.Entry) {g : Nat → BitVec 64} (hb : BaseG c g) {cc : Nat}
    (hg : Ghosts c g cc) (hcc : cc < c.hi) {r : Nat} {b : BitVec 64} {n : Nat}
    (hbn : (head0.regions g)[r]? = some (b, n)) :
    c.fr.Clean b n ∧ ∀ i < n, ¬c.Out (b + BitVec.ofNat 64 i) := by
  by_cases hr : 7 ≤ r
  · obtain ⟨R, hR, o, rfl, hon, hn⟩ := head_win he hg hcc hr hbn
    exact ⟨(he.read_clean hR).sub hon hn, fun i hi ↦ by
      rw [addr_add]; exact he.read_out hR (by omega)⟩
  rw [head0_regions] at hbn
  match r, hbn with
  | 0, hbn => cases hbn; rw [hb.g17]; exact ⟨he.ok.frame_clean,
      fun i hi ↦ Call.Entry.not_out he.ok.frame_clean hi (he.frame_notW hi) (he.frame_notTab hi)⟩
  | 1, hbn => cases hbn; rw [hb.rdi]; exact ⟨he.read_clean Call.env_mem, fun i hi ↦
      he.read_out Call.env_mem hi⟩
  | 2, hbn => cases hbn; rw [hb.g18]; exact ⟨he.ok.got_clean (by decide), fun i hi ↦
      Call.Entry.not_out (he.ok.got_clean (by decide)) hi (he.got_notW (by decide) hi)
        (he.got_notTab (by decide) hi)⟩
  | 3, hbn => cases hbn; rw [hb.g19]; exact ⟨he.ok.got_clean (by decide), fun i hi ↦
      Call.Entry.not_out (he.ok.got_clean (by decide)) hi (he.got_notW (by decide) hi)
        (he.got_notTab (by decide) hi)⟩
  | 4, hbn => cases hbn; rw [hb.g20]; exact ⟨he.ok.got_clean (by decide), fun i hi ↦
      Call.Entry.not_out (he.ok.got_clean (by decide)) hi (he.got_notW (by decide) hi)
        (he.got_notTab (by decide) hi)⟩
  | 5, hbn => cases hbn; rw [hb.g21]; exact ⟨he.ok.got_clean (by decide), fun i hi ↦
      Call.Entry.not_out (he.ok.got_clean (by decide)) hi (he.got_notW (by decide) hi)
        (he.got_notTab (by decide) hi)⟩
  | 6, hbn => cases hbn; rw [hb.g22]; exact ⟨he.read_clean Call.empty_mem, fun i hi ↦
      he.read_out Call.empty_mem hi⟩
  | r + 7, _ => exact absurd (Nat.le_add_left 7 r) hr

omit [Host] in
/-- The head's region 9 is the prediction, region 10 the bounds' window. -/
theorem head0_get9 (g : Nat → BitVec 64) : (head0.regions g)[9]? = some (g 24, 96) := rfl
omit [Host] in
theorem head0_get10 (g : Nat → BitVec 64) : (head0.regions g)[10]? = some (g 25, 16) := rfl

/-! ## Bytes of the segment's own cells and of the done segments -/

omit [Host] in
/-- A byte on the stack below the entry's RSP is on its stack with the return address. -/
theorem scratch_ret {m : MachineData} {n : Nat} {q : BitVec 64} (h : scratch m n q) :
    scratchRet m n q := by
  unfold scratch at h
  unfold scratchRet InRange at *
  omega

/-- **A byte of segment `cc`'s own cells** is data memory at the entry, none of what the runtime
may hand out, off the stack. -/
theorem own_facts (he : c.Entry) {cc : Nat} (h1 : c.lo ≤ cc) (h2 : cc < c.hi) {k : Nat}
    (hk : k < pageCells * c.n) (ho : segOwn (seg0 c.s c.p c.bs cc) k = true) {i : Nat}
    (hi : i < cellBytes) :
    (c.m0.dmem.get? (cellAddr c.pg k + BitVec.ofNat 64 i)).isSome ∧
      ¬c.fr.Heapish (cellAddr c.pg k + BitVec.ofNat 64 i) ∧
      ¬scratchRet c.m0 (c.S + workerFrame) (cellAddr c.pg k + BitVec.ofNat 64 i) := by
  have hw : c.W (cellAddr c.pg k + BitVec.ofNat 64 i) :=
    .inr ⟨cc, h1, h2, k, hk, ho, inRange_of_lt _ hi⟩
  have hm := he.wMapped _ hw
  obtain ⟨-, hown, hscr⟩ := he.wOk _ hw
  refine ⟨hm, fun h ↦ h.elim hown fun h ↦ ?_, hscr⟩
  unfold Unm at h
  rw [Option.isNone_iff_eq_none.mp h] at hm
  cases hm

/-- **A byte of the done segments' footprint** is data memory, none of the runtime's, off the
stack. -/
theorem foot_facts (he : c.Entry) {cc : Nat} (hcc : cc ≤ c.hi) {σ' : RtState}
    {bl : Nat → List Region} {xb : List Region} {d : MachineData}
    (hrt : c.fr.RtNow σ' (xb ++ doneBlocks bl c.lo cc) d) (hk : Kept c.m0.dmem d.dmem)
    {q : BitVec 64} (hq : DoneFoot c cc bl q) :
    (d.dmem.get? q).isSome ∧ ¬σ'.own q ∧ ¬scratchRet c.m0 (c.S + workerFrame) q := by
  -- a byte the worker writes or reads: data memory at the entry, not the runtime's
  have ofW : (c.m0.dmem.get? q).isSome → ¬c.σ.own q →
      ¬scratchRet c.m0 (c.S + workerFrame) q →
      (d.dmem.get? q).isSome ∧ ¬σ'.own q ∧ ¬scratchRet c.m0 (c.S + workerFrame) q :=
    fun hm hown hscr ↦ ⟨hk _ hm, fun h ↦ (hrt.own q h).elim hown (fun h ↦ by
      unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm), hscr⟩
  rcases hq with ⟨c', h1, h2, hs | ho⟩ | ⟨b, hbm, hin⟩ | hK | hT | hR
  · have hw : c.W q := .inl ⟨c', h1, by omega, hs⟩
    exact ofW (he.wMapped q hw) (he.wOk q hw).2.1 (he.wOk q hw).2.2
  · have hw : c.W q := .inr ⟨c', h1, by omega, owned_own he h1 (by omega) ho⟩
    exact ofW (he.wMapped q hw) (he.wOk q hw).2.1 (he.wOk q hw).2.2
  · have hb' : b ∈ xb ++ doneBlocks bl c.lo cc := List.mem_append_right _ hbm
    obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    obtain ⟨hmap, -, hh⟩ := hrt.handed b hb'
    exact ⟨hmap i hi, hrt.at'.2.1.1 b ((hrt.live b).mpr (.inl hb')) i hi, (hh i hi).2.2⟩
  · obtain ⟨hm, hown, hscr⟩ := he.rOk q (.inr (.inl hK))
    exact ofW hm hown hscr
  · obtain ⟨hm, hown, hscr, -⟩ := he.tabW hT
    exact ofW hm hown hscr
  · obtain ⟨hm, hown, hscr, -⟩ := kitRo_safe he hR
    exact ofW hm hown hscr

/-- **A block `malloc` hands out is off the done segments' footprint.** -/
theorem handed_foot (he : c.Entry) {cc : Nat} (hcc : cc ≤ c.hi) {σ' σ'' : RtState}
    {bl : Nat → List Region} {xb : List Region} {d1 d2 : MachineData}
    (hrt : c.fr.RtNow σ' (xb ++ doneBlocks bl c.lo cc) d1) (hk : Kept c.m0.dmem d1.dmem) {S : Nat}
    {p : BitVec 64} {n : Nat} (hH : Handed S σ' σ'' (fun _ ↦ False) d1 d2 p n) :
    ∀ i < n, ¬DoneFoot c cc bl (p + BitVec.ofNat 64 i) := fun i hi hf ↦ by
  obtain ⟨hm, hown, -⟩ := foot_facts he hcc hrt hk hf
  rcases (hH.2.2 i hi).1 with h | h | h
  · exact hown h
  · rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact h

/-- **The segment's blocks after `malloc`** hands out `(p, n)`: still pairwise apart and not
empty. -/
theorem xbDisj_alloc {cc : Nat} {σ' σ'' : RtState} {p : BitVec 64} {n : Nat} {bl : Nat → List Region} {xb : List Region}
    {d : MachineData} (hrt : c.fr.RtNow σ'' ((p, n) :: xb ++ doneBlocks bl c.lo cc) d)
    (hlive : σ''.live.Perm ((p, n) :: σ'.live)) (hxb : ∀ b ∈ xb, b ∈ σ'.live)
    (h : ProverAsm.Statement.TranscriptTier.Disjoint xb ∧ ∀ b ∈ xb, 0 < b.2) (hn : 0 < n) :
    ProverAsm.Statement.TranscriptTier.Disjoint ((p, n) :: xb) ∧ ∀ b ∈ (p, n) :: xb, 0 < b.2 := by
  have hpw : List.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ((p, n) :: σ'.live) :=
    (hlive.pairwise_iff fun h ↦ Or.symm h).1 hrt.at'.2.1.2.1
  have hnw := (hrt.at'.2.1.2.2 (p, n) (hlive.mem_iff.2 (List.mem_cons_self ..))).2.1
  refine ⟨⟨fun r hr ↦ ?_, List.Pairwise.cons (fun b hb ↦ (List.pairwise_cons.mp hpw).1 b (hxb b hb))
    h.1.2⟩, fun b hb ↦ ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hnw
    · exact h.1.1 r hr
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact hn
    · exact h.2 b hb

/-! ## Inside a segment -/

variable [GPowTable T] [SharedGPowTable T]

/-- **`Mid` at the head**: no block of the segment's, its own cells the run's. -/
theorem Mid.of_between (he : c.Entry) {cc : Nat} (h1 : c.lo ≤ cc) (h2 : cc < c.hi)
    {σ' : RtState} {bl : Nat → List Region} {d : MachineData} (hb : Between c cc σ' bl d) :
    Mid c cc σ' bl [] (F0 c) d where
  rt := by rw [List.nil_append]; exact hb.rt
  kept := hb.kept
  frame := hb.frame.mono fun q h ↦ by
    rcases h with h | h | ⟨c', a, b, h⟩ | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨c', a, by omega, h⟩))
    · exact .inr (.inr (.inr h))
  done := hb.done
  table := hb.table
  tabApart := hb.tabApart
  segDisj := hb.segDisj
  cells F' hF k hk ho := by
    cases hF
    have h0 := he.cells cc h1 h2 k hk (by simp [SegRun.segReads, ho])
    refine cellAt_of_same h0 fun i hi ↦ hb.frame _ fun hf ↦ ?_
    obtain ⟨-, hh, hsr⟩ := own_facts he h1 h2 hk ho hi
    obtain ⟨hsl, hoc⟩ := he.ownApart cc h1 h2 k hk ho _ (inRange_of_lt _ hi)
    have h2' : cc < (reg c.m0 .rdx).toNat := h2
    rcases hf with hH | hS | ⟨c', a, b, hs | hoc'⟩ | hT
    · exact hh hH
    · exact hsr (scratch_ret hS)
    · exact hsl ⟨c', a, by omega, hs⟩
    · exact hoc c' a (by omega) (by omega) hoc'
    · exact (he.tabW hT).2.2.2 (.inr ⟨cc, h1, h2, k, hk, ho, inRange_of_lt _ hi⟩)
  xbFoot b hb := nomatch hb
  xbDisj := ⟨⟨(fun _ h ↦ nomatch h), List.Pairwise.nil⟩, fun _ h ↦ nomatch h⟩

/-- **`Mid` after writes**: into what the runtime may hand out or the stack below the entry's RSP,
off the done segments' footprint, the runtime then at `σ''` with the segment's blocks `xb'`. -/
theorem Mid.keep (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Option (Nat → Cell)} {d d' : MachineData} (h : Mid c cc σ' bl xb F d)
    (h1 : c.lo ≤ cc) (h2 : cc < c.hi) (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → c.fr.Heapish q ∨ scratch c.m0 (c.S + workerFrame) q)
    (hfoot : ∀ q, R q → ¬DoneFoot c cc bl q) {σ'' : RtState} {xb' : List Region}
    (hrt : c.fr.RtNow σ'' (xb' ++ doneBlocks bl c.lo cc) d')
    (hxb : ∀ b ∈ xb', ∀ i < b.2, ¬DoneFoot c cc bl (b.1 + BitVec.ofNat 64 i))
    (hxd : ProverAsm.Statement.TranscriptTier.Disjoint xb' ∧ ∀ b ∈ xb', 0 < b.2) :
    Mid c cc σ'' bl xb' F d' where
  rt := hrt
  kept := h.kept.trans hk
  frame := (h.frame.trans hs).mono fun q h ↦ by
    rcases h with h | h
    · exact h
    · rcases hR q h with h | h
      · exact .inl h
      · exact .inr (.inl h)
  done := done_keep h.done hs hfoot
  table := h.table.keep hrt hs hfoot
  tabApart := h.tabApart
  segDisj := h.segDisj
  cells F' hF k hk' ho := cellAt_of_same (h.cells F' hF k hk' ho) fun i hi ↦ hs _ fun hr ↦ by
    obtain ⟨-, hh, hsr⟩ := own_facts he h1 h2 hk' ho hi
    rcases hR _ hr with hH | hS
    · exact hh hH
    · exact hsr (scratch_ret hS)
  xbFoot := hxb
  xbDisj := hxd

/-- **`Mid` after a leaf** that writes only the frame below the entry's RSP. -/
theorem Mid.leaf (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Option (Nat → Cell)} {d d' : MachineData} (h : Mid c cc σ' bl xb F d)
    (h1 : c.lo ≤ cc) (h2 : cc < c.hi) (hk : Kept d.dmem d'.dmem) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8))
    (hs : SameOutside d.dmem d'.dmem (InLim env lim0)) : Mid c cc σ' bl xb F d' :=
  h.keep he h1 h2 hk hs (fun a ha ↦ .inr (frame_write he h0 ha).1)
    (fun a ha hf ↦ (foot_facts he h2.le h.rt h.kept hf).2.2 (scratch_ret (frame_write he h0 ha).1))
    (h.rt.keep hs hk (fun a ha ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_addr (frame_write he h0 ha).2
      exact he.ok.safe_frame h.rt.own hi)
      fun a ha ↦ he.ok.mapped_scratchRet h.kept.toRel (scratch_ret (frame_write he h0 ha).1))
    h.xbFoot h.xbDisj

/-- **`Mid` after a call into the runtime** from the frame's base, its `RtPost` with `G` given
(heapish or on the stack, off the done segments' footprint), the runtime then at `σ''` with the
segment's blocks `xb'`. -/
theorem Mid.call (he : c.Entry) {cc : Nat} {σ' σ'' : RtState} {bl : Nat → List Region}
    {xb xb' : List Region} {F : Option (Nat → Cell)} {d1 d2 : MachineData} (h : Mid c cc σ' bl xb F d1)
    (h1 : c.lo ≤ cc) (h2 : cc < c.hi) (hd : rspOf d1 = c.fr.base) {G : BitVec 64 → Prop}
    (hG : ∀ a, G a → c.fr.Heapish a ∨ scratch c.m0 (c.S + workerFrame) a)
    (hGf : ∀ a, G a → ¬DoneFoot c cc bl a) (hpost : RtPost c.rt c.S σ' σ'' G d1 d2) (hk2 : Kept d1.dmem d2.dmem)
    (hrt : c.fr.RtNow σ'' (xb' ++ doneBlocks bl c.lo cc) d2)
    (hxb : ∀ b ∈ xb', ∀ i < b.2, ¬DoneFoot c cc bl (b.1 + BitVec.ofNat 64 i))
    (hxd : ProverAsm.Statement.TranscriptTier.Disjoint xb' ∧ ∀ b ∈ xb', 0 < b.2) :
    Mid c cc σ'' bl xb' F d2 := by
  obtain ⟨r1, r2, r3, r4⟩ := he.ok.rsp_toNat
  have r1' : c.S + workerFrame ≤ (rspOf c.m0).toNat := r1
  have r3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + workerFrame) := r3
  refine h.keep he h1 h2 hk2 hpost.2.2.2.1 (fun a ha ↦ ?_) (fun a ha hf ↦ ?_) hrt hxb hxd
  · rcases ha with ha | ha | ha | ha
    · exact .inl (h.rt.own a ha)
    · rcases he.ok.scratch_out hd ha with ho | ho
      · exact .inl (.inl ho)
      · refine .inr ?_
        unfold scratch
        unfold InRange at ho ⊢
        exact Nat.lt_of_lt_of_le ho (Nat.le_add_right _ _)
    · exact hG a ha
    · exact .inl (.inr (unm_of_kept h.kept ha))
  · obtain ⟨hm, hown, hscr⟩ := foot_facts he h2.le h.rt h.kept hf
    rcases ha with ha | ha | ha | ha
    · exact hown ha
    · exact hscr (he.ok.scratch_sub hd (scratch_ret ha))
    · exact hGf a ha hf
    · rw [Option.isNone_iff_eq_none.mp ha] at hm; cases hm

/-- **What the worker reads is as at the entry**, inside a segment. -/
theorem Mid.read (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Option (Nat → Cell)} {d : MachineData} (h : Mid c cc σ' bl xb F d)
    (h2 : cc < c.hi) {q : BitVec 64}
    (hq : WorkerR c.K c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.lo c.hi c.pg c.n q) :
    d.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨hmap, hown, hscr⟩ := he.rOk q hq
  refine h.frame q fun hf ↦ ?_
  rcases hf with (hf | hf) | hf | ⟨c', h1, h2', hf⟩ | hf
  · exact hown hf
  · unfold Unm at hf
    rw [Option.isNone_iff_eq_none.mp hf] at hmap
    cases hmap
  · exact hscr (scratch_ret hf)
  · exact (he.wOk q (segW_workerW h1 (by omega) hf)).1 hq
  · exact he.read_notTab hq hf

/-- **A word the worker reads is as at the entry**, inside a segment. -/
theorem Mid.word (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Option (Nat → Cell)} {d : MachineData} (h : Mid c cc σ' bl xb F d)
    (h2 : cc < c.hi) {R : Region} (hR : R ∈ c.reads) {o n v : Nat} (ho : o + n ≤ R.2)
    (hw : WordAt c.m0.dmem (R.1 + BitVec.ofNat 64 o) n v) :
    WordAt d.dmem (R.1 + BitVec.ofNat 64 o) n v :=
  wordAt_of_same hw fun i hi ↦ h.read he h2 (.inl ⟨R, hR, by
    rw [addr_add]; exact inRange_of_lt _ (by omega)⟩)


/-- **A `SafeRo` byte is as at the entry**, inside a segment. -/
theorem Mid.same_ro {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {xb : List Region}
    {F : Option (Nat → Cell)} {d : MachineData} (h : Mid c cc σ' bl xb F d) (hhi : cc < c.hi)
    {q : BitVec 64} (hq : c.SafeRo q) : d.dmem.get? q = c.m0.dmem.get? q :=
  h.frame q fun hf ↦ by
    rcases hf with hH | hs | ⟨c', h1, h2, hw⟩ | hT
    · exact hq.not_heapish hH
    · exact hq.2.2.1 (scratch_ret hs)
    · exact hq.2.2.2.1 (segW_workerW h1 (by omega) hw)
    · exact hq.2.2.2.2 hT

/-- A `SafeRo` byte is not the runtime's inside a segment. -/
theorem Mid.not_own_ro {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {xb : List Region}
    {F : Option (Nat → Cell)} {d : MachineData} (h : Mid c cc σ' bl xb F d) {q : BitVec 64}
    (hq : c.SafeRo q) : ¬σ'.own q :=
  fun ho ↦ hq.not_heapish (h.rt.own q ho)

end

/-- **A load of a word memory holds.** -/
theorem load_of [Host] {E : Env} {r o n v : Nat} {a : BitVec 64} (hb : E.base r = a)
    (h : WordAt E.mem0 (a + BitVec.ofNat 64 o) n v) : E.load r o n = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, h.2]

/-! ## Calls into the runtime -/

/-- A call's effect under a larger outer memory. -/
theorem CallEff.mono {E : Env} {Out Out' : BitVec 64 → Prop} {m0 : MachineData} {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    {d1 d2 : MachineData} (h : CallEff E Out m0 B g' p clim Rc d1 d2) (hO : ∀ a, Out a → Out' a) :
    CallEff E Out' m0 B g' p clim Rc d1 d2 :=
  ⟨h.frame, fun a ha ↦ (h.rc a ha).imp_left (hO a), h.apart, h.kept, h.saved⟩

section
variable [Host] {c : Call T}

/-- **A call into the runtime from a worker's cut**: its `RtPost` with `G` given (heapish), every
region of the cut clean or within a block of `bl` none of whose bytes is in `G`. -/
theorem callEff_seg (he : c.Entry) {σ' σ'' : RtState} {bl : List Region} {d1 d2 : MachineData}
    (hrt : c.fr.RtNow σ' bl d1) (hd : rspOf d1 = c.fr.base) (hk0 : Kept c.m0.dmem d1.dmem)
    {G : BitVec 64 → Prop} (hG : ∀ a, G a → c.fr.Heapish a)
    (hpost : RtPost c.rt c.S σ' σ'' G d1 d2) (hk2 : Kept d1.dmem d2.dmem) {E : Env}
    (hregs : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      c.fr.Clean b n ∨ ∃ q ∈ bl, ∀ i < n, InRange q.1 q.2 (b + BitVec.ofNat 64 i))
    (hGb : ∀ q ∈ bl, ∀ i < q.2, ¬G (q.1 + BitVec.ofNat 64 i))
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)} :
    CallEff E c.Out c.m0 B g' p clim (c.fr.rtFoot σ' d1 G) d1 d2 :=
  CallEff.mono (CallEff.full (Fr.callEff_rt he.ok hrt hd hk0.toRel hG hpost hmapped fun r b n hr i hi ↦ by
    rcases hregs r b n hr with hc | ⟨q, hq, hw⟩
    · exact ⟨Fr.not_own_clean hrt.own hc hi, he.ok.not_scratch_clean hd hc hi,
        fun h ↦ Fr.heapish_not_clean (hG _ h) hc hi rfl⟩
    · obtain ⟨j, hj, hje⟩ := inRange_addr (hw i hi)
      rw [hje]
      refine ⟨hrt.at'.2.1.1 q ((hrt.live q).mpr (.inl hq)) j hj, fun h ↦ ?_, hGb q hq j hj⟩
      exact (hrt.handed q hq).2.2 j hj |>.2.2 (he.ok.scratch_sub hd (scratch_ret h))) hk2)
    fun _ h ↦ .inl h

end

/-! ## Stop entries -/

/-- **A taken null test**: the tested value is `0`. -/
theorem nz_null [Kraken.Labels] {E : Env} {x : Sym} {v : BitVec 64} (h : x.eval E = v)
    (hb : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = true) : v = 0 := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, h, beq_iff_eq] at hb
  exact hb

section
variable [Host] {k : Nat}

/-- **An allocation failure's call**: from a state at directive `j`, whose walk (from `stopS`) ends in calls of `handle_error` returning to `j + 1`,
with RDI not 0 (an allocation failed) and RSP's 8 bytes below it data memory of the run's stack, the run is at a stop. -/
theorem stop_at {ρ : RunCfg} (hR : ρ.Ok) (hp : Placed code k) {j : Nat} {lv : List Leaf}
    (hw : run code (jumpTable code) [] j stopS = some lv)
    (hlv : ∀ lf ∈ lv, lf.stop = .call ProverAsm.Runtime.rawVecHandleErrorLabel (j + 1) ∧ lf.S.reg .rdi = some (.var 0)) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) (hrdi : reg st.data .rdi ≠ 0#64) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) (hstk : ∀ q, InRange (rspOf st.data - 8#64) 8 q → ρ.Stk q)
    (href : Host.refuses) : Eventually ρ.tr ρ.Stp st := by
  let env := Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ => reg st.data .rdi)
    (Host.addrOf (k + (j + 1))).toBitVec
  have hwf : env.WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' _ hne hr hr' => ?_⟩
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have : (rspOf st.data - 8#64).toNat = (rspOf st.data).toNat - 8 := by
          rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
        have := (rspOf st.data).isLt
        show (rspOf st.data - 8#64).toNat + 8 ≤ 2 ^ 64
        omega
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hmap i hi
    · match r, r', hr, hr' with
      | 0, 0, _, _ => exact absurd rfl hne
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      ρ.Rd st.data.dmem (b + BitVec.ofNat 64 i) ∧ ρ.Wr st.data.dmem (b + BitVec.ofNat 64 i) := fun r b n hr i hi => by
    match r, hr with
    | 0, hr =>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact hR.stk _ _ (hstk _ (inRange_of_lt _ hi))
  refine ProverAsm.Runtime.walkE hR hp hw hwf (allOf_of_forall fun lf hlf => ?_) (fun r b n hr i hi ↦ (hreg r b n hr i hi).1)
    (fun r b n hr _ i hi ↦ (hreg r b n hr i hi).2) hpc ?_ (allOf_of_forall fun lf hlf st' hh => ?_)
  · rw [(hlv lf hlf).1]
    rfl
  · refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, rfl, trivial⟩ trivial trivial trivial
    show rspOf st.data = (rspOf st.data - 8#64) + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  · obtain ⟨hs, hr⟩ := hlv lf hlf
    have h := hh.2.2
    rw [hs] at h
    have e : reg st'.data .rdi = reg st.data .rdi := hh.1.regs .rdi _ hr
    exact .done _ (hR.stop _ ⟨_, by simp [ProverAsm.Statement.allocFailureEntries, ProverAsm.Runtime.rawVecHandleErrorLabel], h.1⟩ ⟨.inr ⟨h.1, e ▸ hrdi⟩, href⟩)

/-- The calls of `handle_error` among `stopCalls`. The others (`capacity_overflow`, `expect_failed`, the two bounds checks) are dead: the steps
show it. -/
@[expose] def failCalls : List Nat := [644, 663, 668, 676]

/-- **The calls of `handle_error` for a failed allocation** reach a stop. -/
theorem stop_call {ρ : RunCfg} (hR : ρ.Ok) (hp : Placed code k) {j : Nat} (hj : j ∈ failCalls) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) (hrdi : reg st.data .rdi ≠ 0#64) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) (hstk : ∀ q, InRange (rspOf st.data - 8#64) 8 q → ρ.Stk q)
    (href : Host.refuses) : Eventually ρ.tr ρ.Stp st := by
  have one : ∀ {lf : Leaf} {i : Nat}, lf.stop = .call ProverAsm.Runtime.rawVecHandleErrorLabel i ∧ lf.S.reg .rdi = some (.var 0) →
      ∀ lf' ∈ [lf], lf'.stop = .call ProverAsm.Runtime.rawVecHandleErrorLabel i ∧ lf'.S.reg .rdi = some (.var 0) := fun h lf' h' ↦ by
    rw [List.mem_singleton.mp h']; exact h
  simp only [failCalls, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact stop_at hR hp wStop644 (one ⟨rfl, ok_stop.1⟩) hpc hrdi h8 hmap hstk href
  · exact stop_at hR hp wStop663 (one ⟨rfl, ok_stop.2.1⟩) hpc hrdi h8 hmap hstk href
  · exact stop_at hR hp wStop668 (one ⟨rfl, ok_stop.2.2.1⟩) hpc hrdi h8 hmap hstk href
  · exact stop_at hR hp wStop676 (one ⟨rfl, ok_stop.2.2.2⟩) hpc hrdi h8 hmap hstk href

variable {c : Call T}

/-- **A leaf at a stop entry's call**, RSP 8 into the frame, RDI the alignment that the code has just loaded. -/
theorem stop_leaf (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k) {B : Cut2} (hrs : B.rs.take 1 = [(17, frameSize + 8)])
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize c.Out H B P g st) {S : SState}
    (hm : Match (B.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hrdi : nzLit (S.reg .rdi) = true) {j : Nat} (hj : j ∈ failCalls) (hpc : st'.pc = Host.addrOf (k + j)) (href : Host.refuses) :
    Eventually ρ.tr ρ.Stp st' := by
  have h0 := region0 hrs hA
  have hnw := hA.wf.noWrap 0 _ _ h0
  have hr : rspOf st'.data = c.fr.base + BitVec.ofNat 64 8 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp,
      show (Sym.ptr 0 8 : Sym) = Sym.ptr 0 ((8 : Nat) : Int) from rfl, eval_ptr h0]
  have hb8 : (c.fr.base + BitVec.ofNat 64 8).toNat = c.fr.base.toNat + 8 :=
    toNat_add_ofNat _ 8 (by simp only [frameSize] at hnw; omega)
  have hr' : rspOf st'.data - 8#64 = c.fr.base := by rw [hr, show BitVec.ofNat 64 8 = 8#64 from rfl, BitVec.add_sub_cancel]
  have hnz : reg st'.data .rdi ≠ 0#64 := by
    obtain ⟨v, h, hv⟩ := nzLit_eq hrdi
    rw [show reg st'.data .rdi = BitVec.ofNat 64 v from hm.regs .rdi _ h]
    exact hv
  refine stop_call hρ.ok hp hj hpc hnz (by rw [hr, hb8]; omega) (fun i hi => ?_) (fun q hq ↦ hρ.frame he (by
    rw [hr'] at hq; exact Nat.lt_of_lt_of_le hq (by decide))) href
  rw [hr']
  exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 _ _ h0 i (by simp only [frameSize]; omega))

end

/-! ## The measure -/

theorem inner_lt (j : Nat) (g : Nat → BitVec 64) : inner j g < 2 ^ 150 := by
  have h72 := (g 72).isLt
  have hx : (g 72).toNat * 2 ^ 80 + 24 * 2 ^ 68 + 2 ^ 64 < 2 ^ 150 := by
    have : (g 72).toNat * 2 ^ 80 + 2 ^ 80 ≤ 2 ^ 64 * 2 ^ 80 :=
      by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h72
    have e : (2 : Nat) ^ 64 * 2 ^ 80 = 2 ^ 144 := by rw [← Nat.pow_add]
    have : (24 : Nat) * 2 ^ 68 + 2 ^ 64 < 2 ^ 80 := by omega
    have : (2 : Nat) ^ 144 < 2 ^ 150 := Nat.pow_lt_pow_right (by decide) (by decide)
    omega
  have h64 : (2 : Nat) ^ 64 < 2 ^ 150 := Nat.pow_lt_pow_right (by decide) (by decide)
  unfold inner
  split
  all_goals
    try simp only [Nat.sub_mul]
    generalize (2 : Nat) ^ 150 = P at *
    generalize (2 : Nat) ^ 80 = A at *
    generalize (2 : Nat) ^ 68 = B at *
    generalize (2 : Nat) ^ 64 = C at *
  all_goals first | omega | (split <;> omega) | (split <;> (try split) <;> omega)

theorem phOf_mul (j : Nat) : ∃ m, phOf j = m * 2 ^ 150 := by
  unfold phOf
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

/-- **A later phase of the same segment** (by the phases' weights `phOf`) has a lower measure. -/
theorem μ_lt {c : Call T} {j j' : Nat} (hj : 1 ≤ j) (hj43 : j < finIdx) (hj1' : 1 ≤ j')
    (hj' : j' < finIdx)
    (hph : phOf j' < phOf j) {g g' : Nat → BitVec 64} (h26 : g' 26 = g 26) {d d' : MachineData} :
    μ c j' g' d' < μ c j g d := by
  have hph' : phOf j' + 2 ^ 150 ≤ phOf j := by
    obtain ⟨a, ha⟩ := phOf_mul j'
    obtain ⟨b, hb⟩ := phOf_mul j
    rw [ha, hb] at hph ⊢
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right hph)
  have hi := inner_lt j' g'
  have e1 : μ c j g d = (c.hi - (g 26).toNat) * 2 ^ 160 + phOf j + inner j g := by
    simp only [μ, show ¬j = 0 by omega, show ¬finIdx ≤ j by omega, ↓reduceIte]
  have e2 : μ c j' g' d' = (c.hi - (g 26).toNat) * 2 ^ 160 + phOf j' + inner j' g' := by
    simp only [μ, show ¬j' = 0 by omega, show ¬finIdx ≤ j' by omega, ↓reduceIte, h26]
  rw [e1, e2]
  omega


/-- **Within a phase** (the same weight `phOf`) of the same segment, a lower `inner` is a lower
measure. -/
theorem μ_inner {c : Call T} {j j' : Nat} (hj : 1 ≤ j) (hj43 : j < finIdx) (hj1' : 1 ≤ j')
    (hj' : j' < finIdx) (hph : phOf j' = phOf j) {g g' : Nat → BitVec 64} (h26 : g' 26 = g 26)
    (hin : inner j' g' < inner j g) {d d' : MachineData} : μ c j' g' d' < μ c j g d := by
  have e1 : μ c j g d = (c.hi - (g 26).toNat) * 2 ^ 160 + phOf j + inner j g := by
    simp only [μ, show ¬j = 0 by omega, show ¬finIdx ≤ j by omega, ↓reduceIte]
  have e2 : μ c j' g' d' = (c.hi - (g 26).toNat) * 2 ^ 160 + phOf j' + inner j' g' := by
    simp only [μ, show ¬j' = 0 by omega, show ¬finIdx ≤ j' by omega, ↓reduceIte, h26]
  rw [e1, e2, hph]
  omega

end

end ProverX64V3Clmul.Execute.SegRun.Worker
