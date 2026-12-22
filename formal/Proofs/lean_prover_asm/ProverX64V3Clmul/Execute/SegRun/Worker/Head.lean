module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Inv
public import ProverX64V3Clmul.Execute.SegRun.Worker.Entry
public import ProverAsm.Witness.X64.Tramp.Run.Kit

/-!
# The segment worker (x86-64): the segment's head

At the head of segment `cc` (`Worker.Cuts.head`, directive `15`), the closures' regions 7 to 14
are the environment's (`Ghosts`): the `map_collect` closure, the dispatch closure, the prediction,
the bounds' window `bounds[cc]`, `bounds[cc + 1]`, the outputs' pointer, `par_lo`, the streams'
and the counts' `Vec`s; segments `lo` to `cc - 1` are done (`Between`). `Ph` is the head's fact,
`Pfin` the return's.

An edge reaches the head as `head0`: the closures' regions new (`fresh_head0`, from the read
areas), their words not yet known. `head_of_head0` adds them from the environment's words, which
are as at the entry (`Between.read`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun

@[expose] public section

variable {T : Type}

/-- **The closures' ghosts at segment `cc`.** -/
structure Ghosts (c : Call T) (g : Nat → BitVec 64) (cc : Nat) : Prop where
  c26 : g 26 = BitVec.ofNat 64 cc
  mc : g 120 = c.E.mc
  dc : g 23 = c.E.dc
  pr : g 24 = c.E.pr
  bw : g 25 = c.E.bp + BitVec.ofNat 64 (8 * cc)
  op : g 27 = c.E.op
  plo : g 33 = c.E.plo
  sv : g 35 = c.E.sv
  cv : g 36 = c.E.cv
  bp : g 28 = c.E.bp
  len : g 29 = BitVec.ofNat 64 c.bs.length
  pv : g 32 = c.E.pv
  ga : g 34 = c.E.ga
  pl : g 37 = c.E.pl
  a : g 30 = BitVec.ofNat 64 (c.bs.getD cc 0)
  b : g 31 = BitVec.ofNat 64 (c.bs.getD (cc + 1) 0)
  base : g 38 = c.E.base

/-- **At segment `cc`'s head**: `lo ≤ cc < hi`, the closures' ghosts, segments `lo` to `cc - 1`
done, the direction flag clear. -/
def Ph [GPowTable T] [SharedGPowTable T] [Kraken.Labels] (c : Call T) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ cc σ' bl, c.lo ≤ cc ∧ cc < c.hi ∧ Ghosts c g cc ∧ Between c cc σ' bl d ∧ d.df = false

/-- **At the return**: every segment of the range done (`cc` is `hi`, or `lo` if the range is
empty), the direction flag clear. -/
def Pfin [GPowTable T] [SharedGPowTable T] [Kraken.Labels] (c : Call T) (_ : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ cc σ' bl, c.hi ≤ cc ∧ (cc = c.lo ∨ cc = c.hi) ∧ Between c cc σ' bl d ∧ d.df = false

end

public section

variable {T : Type}

theorem head0_regions (g : Nat → BitVec 64) :
    head0.regions g = [(g 17, frameSize + 8), (g Reg64.rdi.idx, 8), (g 18, 8), (g 19, 8),
      (g 20, 8), (g 21, 8), (g 22, 32), (g 120, 16), (g 23, 72), (g 24, 96), (g 25, 16),
      (g 27, 8), (g 33, 8), (g 35, 24), (g 36, 24)] := rfl

theorem head_regions (g : Nat → BitVec 64) : head.regions g = head0.regions g := rfl

/-- `8 x` as the code scales an index. -/
theorem mul8 (x : Nat) : BitVec.ofNat 64 x * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    ← Nat.mul_mod, Nat.mul_comm]

/-- An 8-byte word read from memory is below `2 ^ 64`. -/
theorem wordAt_lt8 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]
  exact digitSum_lt _ (fun _ ↦ UInt8.toNat_lt _) 8

/-- A word whose bytes are unchanged. -/
theorem wordAt_of_same {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a n v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

/-- **A word the worker reads is as at the entry.** -/
theorem Between.word (he : c.Entry) {cc : Nat} (hcc : cc ≤ c.hi) {σ' : RtState}
    {bl : Nat → List Region} {d : MachineData} (hb : Between c cc σ' bl d) {R : Region}
    (hR : R ∈ c.reads) {o v : Nat} (ho : o + 8 ≤ R.2)
    (h : WordAt c.m0.dmem (R.1 + BitVec.ofNat 64 o) 8 v) :
    WordAt d.dmem (R.1 + BitVec.ofNat 64 o) 8 v :=
  wordAt_of_same h fun i hi ↦ hb.read he hcc (.inl ⟨R, hR, by
    rw [addr_add]; exact inRange_of_lt _ (by omega)⟩)

/-- A word at the start of a read area is as at the entry. -/
theorem Between.word0 (he : c.Entry) {cc : Nat} (hcc : cc ≤ c.hi) {σ' : RtState}
    {bl : Nat → List Region} {d : MachineData} (hb : Between c cc σ' bl d) {R : Region}
    (hR : R ∈ c.reads) {v : Nat} (ho : 8 ≤ R.2) (h : WordAt c.m0.dmem R.1 8 v) :
    WordAt d.dmem (R.1 + BitVec.ofNat 64 0) 8 v :=
  hb.word he hcc hR (o := 0) (by omega) (by rw [BitVec.add_zero]; exact h)

omit [GPowTable T] [SharedGPowTable T] in
/-- A known word's bytes: the region's base `a`, the value `x`. -/
theorem known_word {env : Env} {d : DataMem} {r off : Nat} {a x : BitVec 64} {v : Sym}
    (hb : env.base r = a) (hv : v.eval env = x) (h : WordAt d (a + BitVec.ofNat 64 off) 8 x.toNat) :
    ∀ i < 8, d.get? (env.base r + BitVec.ofNat 64 (off + i)) = some (Sym.byteOf (v.eval env) i) := by
  intro i hi
  rw [hb, hv]
  exact word_bytes h i hi

omit [GPowTable T] [SharedGPowTable T] in
/-- The head's closures' regions are windows of the read areas. -/
theorem head_win (he : c.Entry) {g : Nat → BitVec 64} {cc : Nat} (hg : Ghosts c g cc)
    (hcc : cc < c.hi) {r : Nat} (hr : 7 ≤ r) {b : BitVec 64} {n : Nat}
    (hb : (head0.regions g)[r]? = some (b, n)) :
    ∃ R ∈ c.reads, ∃ o, b = R.1 + BitVec.ofNat 64 o ∧ o + n ≤ R.2 ∧ 0 < n := by
  have hlen : c.hi < c.bs.length := he.hi
  rw [head0_regions] at hb
  have z : ∀ x : BitVec 64, x = x + BitVec.ofNat 64 0 := fun x ↦ (BitVec.add_zero x).symm
  match r, hb with
  | 7, hb => cases hb; rw [hg.mc]; exact ⟨_, Call.mc_mem, 0, z _, by simp, by decide⟩
  | 8, hb => cases hb; rw [hg.dc]; exact ⟨_, Call.dc_mem, 0, z _, by simp, by decide⟩
  | 9, hb => cases hb; rw [hg.pr]; exact ⟨_, Call.pr_mem, 0, z _, by simp [predBytes], by decide⟩
  | 10, hb => cases hb; rw [hg.bw]; exact ⟨_, Call.bp_mem, 8 * cc, rfl, by simp; omega, by decide⟩
  | 11, hb => cases hb; rw [hg.op]; exact ⟨_, Call.op_mem, 0, z _, by simp, by decide⟩
  | 12, hb => cases hb; rw [hg.plo]; exact ⟨_, Call.plo_mem, 0, z _, by simp, by decide⟩
  | 13, hb => cases hb; rw [hg.sv]; exact ⟨_, Call.sv_mem, 0, z _, by simp, by decide⟩
  | 14, hb => cases hb; rw [hg.cv]; exact ⟨_, Call.cv_mem, 0, z _, by simp, by decide⟩

/-- **The head's closures are new and clean** at an edge into `head0`. -/
theorem fresh_head0 (he : c.Entry) {cc : Nat} (hcc : cc < c.hi) {σ' : RtState}
    {bl : Nat → List Region} {d : MachineData} (hb : Between c cc σ' bl d)
    {g : Nat → BitVec 64} (hg : Ghosts c g cc) (h17 : g 17 = c.fr.base) :
    Fresh2 c.m0 d c.Out head0 g 7 := by
  intro r hr b n hbn
  obtain ⟨R, hR, o, rfl, hon, hn⟩ := head_win he hg hcc hr hbn
  have hRc := he.read_clean hR
  have hcl := hRc.sub hon hn
  refine ⟨fun i hi ↦ hb.kept _ (hcl.2.1 i hi), hcl.1, fun r2 b2 n2 hne hb2 hro ↦ ?_,
    fun _ i hi ↦ by rw [addr_add]; exact he.read_out hR (by omega), fun h ↦ by cases h⟩
  have hr15 : r < 15 := by
    have := regions_lt (B := head0.toCut) hbn
    simpa [head0, head, entryRs, envRs] using this
  have hro' : r2 ∉ head0.ro := by
    rcases hro with h | h
    · exact absurd (by simp [head0, head, roRs]; omega) h
    · exact h
  have hr2 : r2 < 15 := by
    have := regions_lt (B := head0.toCut) hb2
    simpa [head0, head, entryRs, envRs] using this
  have h0 : r2 = 0 := by
    simp only [head0, head, roRs, List.mem_cons, List.not_mem_nil, or_false] at hro'
    omega
  subst h0
  rw [head0_regions, h17] at hb2
  cases hb2
  have hf := he.read_frame hR (by omega)
  have hnw := hRc.1
  unfold NoWrap at hnw
  have e1 : frameSize = 2096 := rfl
  have e2 : workerFrame = 2096 := rfl
  unfold Apart at hf ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [GPowTable T] [SharedGPowTable T] in
/-- **The head's aliases** under the closures' ghosts. -/
theorem aliases_head {g : Nat → BitVec 64} {cc : Nat} (hg : Ghosts c g cc) {env : Env}
    (h10 : env.regions[10]? = some (g 25, 16)) (hv : ∀ j, env.vars j = g j) :
    ∀ q ∈ head.aliases, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [head, bwinA, bwinA1, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> show _ = env.base 10 + _ <;> rw [Env.base_eq h10]
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hv, hg.bp, hg.c26, hg.bw]
    rw [mul8, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hv, hg.bp, hg.c26, hg.bw]
    rw [show BitVec.ofNat 64 cc + BitVec.ofNat 64 1 = BitVec.ofNat 64 (cc + 1) from
        (BitVec.ofNat_add _ _).symm, mul8, BitVec.add_assoc,
      show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    congr 2

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] in
/-- A word below `2 ^ 64`, as a `BitVec`'s number. -/
theorem toNat_of_word {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    (BitVec.ofNat 64 v).toNat = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordAt_lt8 h)]

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] in
/-- `getD` at an index in range. -/
theorem getD_of_lt {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

end

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **The head, its words added**: at `head0` with the head's facts, the machine is at `head`. -/
theorem head_of_head0 (he : c.Entry) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out H head0 (Ph c) g st) :
    At2 k c.m0 frameSize c.Out H head (Ph c) g st := by
  obtain ⟨cc, σ', bl, hlo, hcc, hg, hb, -⟩ := hA.p
  have hle : cc ≤ c.hi := Nat.le_of_lt hcc
  have hlen : c.hi < c.bs.length := he.hi
  have ev := he.env
  set env := head0.envAt k g st.data with henv
  have hr : ∀ r : Nat, env.regions[r]? = (head0.regions g)[r]? := fun _ ↦ rfl
  have base : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (head0.regions g)[r]? = some (b, n) → env.base r = b := fun r b n h ↦
    Env.base_eq (by rw [hr]; exact h)
  have b1 : env.base 1 = c.E.env := by
    rw [base 1 _ 8 (by rw [head0_regions]; rfl), hA.fixed.regs .rdi]; exact he.envReg
  have b7 : env.base 7 = c.E.mc := by rw [base 7 _ 16 (by rw [head0_regions]; rfl), hg.mc]
  have b8 : env.base 8 = c.E.dc := by rw [base 8 _ 72 (by rw [head0_regions]; rfl), hg.dc]
  have b9 : env.base 9 = c.E.pr := by rw [base 9 _ 96 (by rw [head0_regions]; rfl), hg.pr]
  have b10 : env.base 10 = c.E.bp + BitVec.ofNat 64 (8 * cc) := by
    rw [base 10 _ 16 (by rw [head0_regions]; rfl), hg.bw]
  have b11 : env.base 11 = c.E.op := by rw [base 11 _ 8 (by rw [head0_regions]; rfl), hg.op]
  have b12 : env.base 12 = c.E.plo := by rw [base 12 _ 8 (by rw [head0_regions]; rfl), hg.plo]
  have b13 : env.base 13 = c.E.sv := by rw [base 13 _ 24 (by rw [head0_regions]; rfl), hg.sv]
  have b14 : env.base 14 = c.E.cv := by rw [base 14 _ 24 (by rw [head0_regions]; rfl), hg.cv]
  have p0 : ∀ r, (Sym.ptr r 0).eval env = env.base r := fun r ↦ by
    show env.base r + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have vv : ∀ j, (Sym.var j).eval env = g j := fun _ ↦ rfl
  have W := fun {R : Region} (hR : R ∈ c.reads) {o v : Nat} (ho : o + 8 ≤ R.2)
      (h : WordAt c.m0.dmem (R.1 + BitVec.ofNat 64 o) 8 v) ↦ hb.word he hle hR ho h
  have W0 := fun {R : Region} (hR : R ∈ c.reads) {v : Nat} (ho : 8 ≤ R.2)
      (h : WordAt c.m0.dmem R.1 8 v) ↦ hb.word0 he hle hR ho h
  have bnd : ∀ j (hj : j < c.bs.length), WordAt st.data.dmem
      (c.E.bp + BitVec.ofNat 64 (8 * j)) 8 (BitVec.ofNat 64 (c.bs.getD j 0)).toNat := fun j hj ↦ by
    have h := he.bounds j hj
    rw [getD_of_lt hj, toNat_of_word h]
    exact W Call.bp_mem (by simp; omega) h
  refine hA.reshape (ws := head.words) (al := head.aliases) (fun w hw i hi ↦ ?_)
    (aliases_head hg (by rw [hr, head0_regions]; rfl) fun _ ↦ rfl) hA.p
  simp only [head, List.mem_append] at hw
  rcases hw with (hw | hw) | hw
  · exact hA.m.known w (List.mem_append_left _ hw) i hi
  · exact hA.m.known w (List.mem_append_right _ hw) i hi
  simp only [envWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact known_word b1 (by rw [p0, b7]) (W0 Call.env_mem (by simp) ev.env) i hi
  · exact known_word b7 (by rw [p0, b11]) (W0 Call.mc_mem (by simp) ev.op) i hi
  · exact known_word b7 (by rw [p0, b8]) (W Call.mc_mem (o := 8) (by simp) ev.dc) i hi
  · exact known_word b8 (by rw [vv, hg.bp]) (W0 Call.dc_mem (by simp) ev.bp) i hi
  · exact known_word b8 (by rw [vv, hg.len])
      (by rw [toNat_of_word ev.len]; exact W Call.dc_mem (o := 8) (by simp) ev.len) i hi
  · exact known_word b8 (by rw [p0, b9]) (W Call.dc_mem (o := 16) (by simp) ev.pr) i hi
  · exact known_word b8 (by rw [vv, hg.pv]) (W Call.dc_mem (o := 24) (by simp) ev.pv) i hi
  · exact known_word b8 (by rw [p0, b12]) (W Call.dc_mem (o := 32) (by simp) ev.plo) i hi
  · exact known_word b8 (by rw [vv, hg.ga]) (W Call.dc_mem (o := 40) (by simp) ev.ga) i hi
  · exact known_word b8 (by rw [p0, b13]) (W Call.dc_mem (o := 48) (by simp) ev.sv) i hi
  · exact known_word b8 (by rw [p0, b14]) (W Call.dc_mem (o := 56) (by simp) ev.cv) i hi
  · exact known_word b8 (by rw [vv, hg.pl]) (W Call.dc_mem (o := 64) (by simp) ev.pl) i hi
  · exact known_word b10 (by rw [vv, hg.a]) (by rw [BitVec.add_zero]; exact bnd cc (by omega))
      i hi
  · refine known_word b10 (by rw [vv, hg.b]) ?_ i hi
    rw [addr_add, show 8 * cc + 8 = 8 * (cc + 1) by omega]
    exact bnd (cc + 1) (by omega)
  · exact known_word b11 (by rw [vv, hg.base]) (W0 Call.op_mem (by simp) ev.base) i hi

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
