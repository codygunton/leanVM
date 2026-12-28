module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps40
public import ProverX64V3Clmul.Execute.SegRun.Worker.Next

/-!
# The segment worker (x86-64): output `c`'s slot (node 45)

- `slot_*`: segment `cc`'s output slot (`584` bytes at `base + 584 cc`): written by the worker
  (`WorkerW`), so data memory, not wrapping, not outer memory, apart from every region of a later
  cut (`slot_apart`);
- `slot_aliases`: the aliases of `slot` and `outW`, the slot at region 16;
- `free2_step` (45): to `slot`, the slot's region new.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region VecHdrAt)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell ExecError)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable segOut segMachine)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

/-! ## The slot -/

section
variable [Kraken.Labels] {c : Call T}

/-- Segment `cc`'s slot's address. -/
theorem slot_toNat (he : c.Entry) {cc : Nat} (h2 : cc < c.hi) :
    (SegRun.slot c.E.base cc).toNat = c.E.base.toNat + outBytes * cc ∧
      c.E.base.toNat + outBytes * (cc + 1) < 2 ^ 64 := by
  have hlow : c.E.base.toNat + outBytes * c.hi < 2 ^ 64 := he.slotsLow
  have hle : outBytes * (cc + 1) ≤ outBytes * c.hi := Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_, by omega⟩
  unfold SegRun.slot
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold outBytes at *; omega),
    Nat.mod_eq_of_lt (by unfold outBytes at *; omega)]

omit [Kraken.Labels] in
/-- A byte of segment `cc`'s slot is one the worker writes. -/
theorem slot_W {cc : Nat} (h1 : c.lo ≤ cc) (h2 : cc < c.hi) {q : BitVec 64}
    (hq : InRange (SegRun.slot c.E.base cc) outBytes q) : c.W q :=
  .inl ⟨cc, h1, h2, hq⟩

/-- **Segment `cc`'s slot is clean**: not wrapping, data memory, none of it outer memory. -/
theorem slot_clean (he : c.Entry) {cc : Nat} (h1 : c.lo ≤ cc) (h2 : cc < c.hi) :
    c.fr.Clean (SegRun.slot c.E.base cc) outBytes := by
  obtain ⟨e, hlt⟩ := slot_toNat he h2
  refine Fr.clean_of_bytes (by unfold NoWrap; rw [e]; unfold outBytes at *; omega) fun i hi ↦ ?_
  have hw := slot_W h1 h2 (inRange_of_lt _ hi)
  exact ⟨he.wMapped _ hw, (he.wOk _ hw).2.1, (he.wOk _ hw).2.2⟩

/-- A byte of segment `cc`'s slot is not the worker's outer memory. -/
theorem slot_notOut (he : c.Entry) {cc : Nat} (h1 : c.lo ≤ cc) (h2 : cc < c.hi) {i : Nat}
    (hi : i < outBytes) : ¬c.Out (SegRun.slot c.E.base cc + BitVec.ofNat 64 i) := by
  rintro (h | ⟨c', a, b, k, hk, ho, hin⟩ | h)
  · exact (slot_clean he h1 h2).2.2 i hi h
  · exact (he.ownApart c' a b k hk ho _ hin).1 ⟨cc, h1, h2, inRange_of_lt _ hi⟩
  · exact (he.tabW h).2.2.2 (slot_W h1 h2 (inRange_of_lt _ hi))

/-- A byte of segment `cc`'s slot is not what the runtime may hand out. -/
theorem slot_not_heapish (he : c.Entry) {cc : Nat} (h1 : c.lo ≤ cc) (h2 : cc < c.hi)
    {q : BitVec 64} (hq : InRange (SegRun.slot c.E.base cc) outBytes q) : ¬c.fr.Heapish q := by
  have hw := slot_W h1 h2 hq
  rintro (h | h)
  · exact (he.wOk _ hw).2.1 h
  · have := he.wMapped _ hw
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **No byte of a later cut's first sixteen regions is written by the worker** outside its frame:
they are the frame, the GOT slots and windows of what it reads. -/
theorem seg_notW (he : c.Entry) {g : Nat → BitVec 64} (hb : BaseG c g) {cc : Nat}
    (hg : Ghosts c g cc) (hcc : cc < c.hi) {B : Cut2} (hrs : B.rs.take 16 = segRs) {r : Nat}
    (hr : r < 16) {b : BitVec 64} {n : Nat} (hbn : (B.regions g)[r]? = some (b, n)) :
    ∀ i < n, ¬c.W (b + BitVec.ofNat 64 i) := by
  have rd : ∀ {R : Region}, R ∈ c.reads → n ≤ R.2 → b = R.1 →
      ∀ i < n, ¬c.W (b + BitVec.ofNat 64 i) := fun hR hle hbR i hi ↦ by
    rw [hbR]; exact he.read_notW (.inl ⟨_, hR, inRange_of_lt _ (by omega)⟩)
  rcases Nat.lt_or_ge r 15 with h15 | h15
  · rw [seg_regions (segRs_take15 hrs) g h15] at hbn
    by_cases h7 : 7 ≤ r
    · obtain ⟨R, hR, o, rfl, hon, -⟩ := head_win he hg hcc h7 hbn
      intro i hi
      rw [addr_add]
      exact he.read_notW (.inl ⟨_, hR, inRange_of_lt _ (by omega)⟩)
    rw [head0_regions] at hbn
    match r, hbn with
    | 0, hbn => cases hbn; rw [hb.g17]; exact fun i hi ↦ he.frame_notW hi
    | 1, hbn => cases hbn; exact rd Call.env_mem (le_refl _) hb.rdi
    | 2, hbn => cases hbn; rw [hb.g18]; exact fun i hi ↦ he.got_notW (by decide) hi
    | 3, hbn => cases hbn; rw [hb.g19]; exact fun i hi ↦ he.got_notW (by decide) hi
    | 4, hbn => cases hbn; rw [hb.g20]; exact fun i hi ↦ he.got_notW (by decide) hi
    | 5, hbn => cases hbn; rw [hb.g21]; exact fun i hi ↦ he.got_notW (by decide) hi
    | 6, hbn => cases hbn; exact rd Call.empty_mem (le_refl _) hb.g22
    | r + 7, _ => exact absurd (Nat.le_add_left 7 r) h7
  · obtain rfl : r = 15 := by omega
    rw [segRs_get15 hrs] at hbn
    cases hbn
    exact rd Call.pv_mem (le_refl _) hg.pv

omit [Kraken.Labels] in
/-- A later cut's first sixteen regions are not empty. -/
theorem seg_pos {g : Nat → BitVec 64} {B : Cut2} (hrs : B.rs.take 16 = segRs) {r : Nat}
    (hr : r < 16) {b : BitVec 64} {n : Nat} (hbn : (B.regions g)[r]? = some (b, n)) : 0 < n := by
  rcases Nat.lt_or_ge r 15 with h15 | h15
  · rw [seg_regions (segRs_take15 hrs) g h15] at hbn
    exact head0_pos hbn
  · obtain rfl : r = 15 := by omega
    rw [segRs_get15 hrs] at hbn
    cases hbn
    decide

/-- **Segment `cc`'s slot is apart from a later cut's first sixteen regions.** -/
theorem slot_apart_seg (he : c.Entry) {g : Nat → BitVec 64} (hb : BaseG c g) {cc : Nat}
    (hg : Ghosts c g cc) (h1 : c.lo ≤ cc) (hcc : cc < c.hi) {B : Cut2}
    (hrs : B.rs.take 16 = segRs) {r : Nat} (hr : r < 16) {b : BitVec 64} {n : Nat}
    (hbn : (B.regions g)[r]? = some (b, n)) : Apart (SegRun.slot c.E.base cc) outBytes b n :=
  apart_of_bytes (by decide) (seg_pos hrs hr hbn) fun i hi hin ↦
    seg_notW he hb hg hcc hrs hr hbn i hi (slot_W h1 hcc hin)

end

/-! ## The slot's region -/

section
variable [Kraken.Labels] {c : Call T}

/-- `slotAddr` is segment `cc`'s slot. -/
theorem slotAddr_eval {env : Env} {cc : Nat} (hg : Ghosts c env.vars cc) :
    slotAddr.eval env = SegRun.slot c.E.base cc := by
  show env.vars 38 + env.vars 26 * BitVec.ofNat 64 584 = _
  rw [hg.base, hg.c26, BitVec.mul_comm, ← BitVec.ofNat_mul]
  rfl

variable [Host] {k : Nat}

/-- **The aliases of a cut with the slot at region 16** (`slot`, `outW`): the later cuts', and
`slotAddr` the slot's base. -/
theorem slot_aliases {B : Cut2} (hrs : B.rs.take 16 = segRs) (h16 : B.rs[16]? = some (166, 584))
    (hal : B.aliases = segAl ++ [(slotAddr, 16, 0)]) {g : Nat → BitVec 64} {cc : Nat}
    (hg : Ghosts c g cc) (h166 : g 166 = SegRun.slot c.E.base cc) {d : MachineData} :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hal, List.mem_append] at hq
  rcases hq with hq | hq
  · exact seg_aliases hg (segRs_get10 hrs _) (segRs_get15 hrs _) (fun _ ↦ rfl) q hq
  · simp only [List.mem_singleton] at hq
    subst hq
    have hb : (B.envAt k g d).base 16 = g 166 :=
      Env.base_eq (show (B.regions g)[16]? = _ by rw [Cut.regions_get, h16]; rfl)
    show slotAddr.eval (B.envAt k g d) = _
    rw [slotAddr_eval (env := B.envAt k g d) hg, hb, h166, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]

omit [Host] in
/-- **The slot's region is fresh** at an edge into a cut with the slot at region 16. -/
theorem slot_fresh (he : c.Entry) {B : Cut2} (hrs : B.rs.take 16 = segRs)
    (h16 : B.rs[16]? = some (166, 584)) (hlen : B.rs.length = 17) (hborn : B.born = [])
    {g : Nat → BitVec 64} (hb : BaseG c g) {cc : Nat} (hg : Ghosts c g cc) (h1 : c.lo ≤ cc)
    (hcc : cc < c.hi) (h166 : g 166 = SegRun.slot c.E.base cc) {d : MachineData}
    (hk : Kept c.m0.dmem d.dmem) : Fresh2 c.m0 d c.Out B g 16 := by
  have e16 : (B.regions g)[16]? = some (SegRun.slot c.E.base cc, outBytes) := by
    rw [Cut.regions_get, h16]; simp [h166, outBytes]
  intro r hr b n hbn
  have hr16 : r = 16 := by
    have := regions_lt (B := B.toCut) hbn
    rw [show B.toCut.rs = B.rs from rfl, hlen] at this
    omega
  subst hr16
  rw [e16] at hbn
  cases hbn
  have hcl := slot_clean he h1 hcc
  refine ⟨fun i hi ↦ hk _ (hcl.2.1 i hi), hcl.1, fun r2 b2 n2 hne hb2 _ ↦ ?_,
    fun _ i hi ↦ slot_notOut he h1 hcc hi, fun h ↦ by rw [hborn] at h; cases h⟩
  have hr2 : r2 < 16 := by
    have := regions_lt (B := B.toCut) hb2
    rw [show B.toCut.rs = B.rs from rfl, hlen] at this
    omega
  exact slot_apart_seg he hb hg h1 hcc hrs hr2 hb2

end

/-! ## Node 45 -/

section
variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

omit [Host] in
/-- The output's decision with the same tag. -/
theorem Decided.ghost {g g' : Nat → BitVec 64} {cc : Nat}
    {r : Except ExecError (Bool × (WalkState T × SegOut))} {y : WalkState T × SegOut}
    {bo : List Region} {dw : DataMem} {d : MachineData} (h : Decided c g cc r y bo dw d)
    (h165 : g' 165 = g 165) : Decided c g' cc r y bo dw d := by
  refine ⟨h.walk, ?_⟩
  rw [h165]
  exact h.out

/-- **To the slot** (`free2`, node 45): the slot's address in ghost 166, its region new. -/
theorem free2_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 45) free2 (Pdec cbNone c) g st) : Goal k ρ c 45 g st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ok25, -⟩ :=
    ok_outs
  obtain ⟨cc, cb, r, y, bo, dw, hseg, hpost, hdec⟩ := hA.p
  set E := free2.envAt k g st.data with hE
  have hbg : BaseG c g := base_of (B := free2) rfl rfl he hA
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hseg.gh hseg.hi) wFree2 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _hc, hpc⟩ ↦ ?_, trivial⟩
  have hpc : st'.pc = Host.addrOf (k + slot.i) := hpc
  set g' := gOf [(166, slotAddr)] E with hg'
  have hk : ∀ j ∈ keepIdx, g' j = g j := fun j hj ↦ gOf_keep (by decide) E j hj
  have hgo : ∀ j, j ≠ 166 → g' j = g j := fun j hj ↦ by rw [hg', gOf_none (by simp [hj])]; rfl
  have hgh' := hseg.gh.keep hk
  have h166 : g' 166 = SegRun.slot c.E.base cc := by
    show slotAddr.eval E = _
    exact slotAddr_eval (env := E) hseg.gh
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (mem_nil_of_edgeL ok25)
  simp only [edgeL, Bool.and_eq_true] at ok25
  have hB : At2 k c.m0 frameSize c.Out (heap c 46) slot (Pdec cbNone c) g' st' := by
    refine hA.next hm hpc ok25.1 (slot_fresh he rfl rfl rfl rfl (hbg.keep hk) hgh' hseg.lo
      hseg.hi h166 (hA.kept.trans (hm.kept_ro hA.wf)))
      (slot_aliases rfl rfl rfl hgh' h166) ?_ (covered_cov (fun _ _ ↦ rfl) ok25.2 fun _ h ↦ h)
      ⟨cc, cb, r, y, bo, dw, ?_, hpost.keep (hgo 39 (by decide)) (hgo 41 (by decide))
        (hgo 42 (by decide)), ?_⟩
    · intro q hq
      simp only [slot, ocut, List.mem_singleton] at hq
      subst hq
      show (g' 39).toNat < _
      rw [hgo 39 (by decide), hpost.n, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans hpost.nlt (by decide))]
      exact hpost.nlt
    · exact hseg.same he hd (hm.df.trans hseg.df) hk
    · refine (hdec.keep (d' := st'.data) (R := fun _ ↦ False) (fun p _ ↦ by rw [hd])
        (fun _ _ h ↦ h) (fun _ _ h ↦ h) fun _ _ _ h ↦ h).ghost (hgo 165 (by decide))
  exact .done _ (.inr ⟨46, _, hB, μ_lt (by decide) (by decide) (by decide) (by decide)
    (by decide) (hgo 26 (by decide))⟩)

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
