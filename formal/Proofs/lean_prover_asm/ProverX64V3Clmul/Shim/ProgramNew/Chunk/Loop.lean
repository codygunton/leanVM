module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Walk
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Inv
public import ProverAsm.Heavy

/-!
# The blocks loop between the words

`chunk_to_H` (the block's start: the empty map), `H_step` (the block's end, `coll`, or a word
left, `W`), `W_step` (a zero word: the next `W` or `coll`; a key, `K`), and `chunk_step_of`:
`ChunkStep` from a key's insert (`InsertStep`), by induction on the words left.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (BaseOk fresh_blk lim0_scratch)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-! ## The executor's arithmetic -/

theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low]

theorem ult64 (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low, ext]

theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp [BinOp.apply, low, ext]

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

theorem and64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply, low, ext]

theorem trunc32 (x : BitVec 64) (h : x.toNat < 2 ^ 32) : UnOp.apply .trunc .W32 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt h]
  exact Nat.mod_eq_of_lt x.isLt

/-- The block's words, `min x 2^14`, as the code computes them. -/
theorem take_eval {x : Nat} (hx : x < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 16384) = true then
      BitVec.ofNat 64 x else BitVec.ofNat 64 16384) = BitVec.ofNat 64 (min x 16384) := by
  rw [ult64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by omega)]
  by_cases h : x < 16384
  · have hm : min x 16384 = x := Nat.min_eq_left (by omega)
    simp [h, hm]
  · have hm : min x 16384 = 16384 := Nat.min_eq_right (by omega)
    simp [h, hm]

theorem ofNat_sub_ofNat {a b : Nat} (hb : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hb]
  rw [this, BitVec.add_sub_cancel]

/-- Two word addresses of the stacked buffer are equal exactly when their indices are. -/
theorem addr_eq_iff {p : BitVec 64} {a b : Nat} (ha : 8 * a < 2 ^ 64) (hb : 8 * b < 2 ^ 64) :
    p + BitVec.ofNat 64 (8 * a) = p + BitVec.ofNat 64 (8 * b) ↔ a = b := by
  constructor
  · intro h
    have h2 : BitVec.ofNat 64 (8 * a) = BitVec.ofNat 64 (8 * b) := by simpa using h
    have h1 := congrArg BitVec.toNat h2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
    omega
  · rintro rfl; rfl

theorem addr_next (p : BitVec 64) (w : Nat) :
    p + BitVec.ofNat 64 (8 * w) + BitVec.ofInt 64 8 = p + BitVec.ofNat 64 (8 * (w + 1)) := by
  rw [BitVec.add_assoc, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  congr 2

/-- The blocks' count: block `cj` starts below the stacked words' end. -/
theorem lo_lt {n cj : Nat} (h : cj < nBlk n) : 2 ^ 14 * cj < 16 * n := by
  unfold nBlk at h
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- The stacked bytecode's words: `16 n`, and `128 n < 2^64`. -/
theorem n_bounds {cj : Nat} {ex : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}
    (h : BlkG rt r cj ex g d) : 0 < r.prog.length ∧ 128 * r.prog.length < 2 ^ 64 := by
  obtain ⟨-, h0, h57, -⟩ := h
  exact ⟨h0, by omega⟩

/-- The edge's memory facts: what a leaf writing the frame alone left. -/
theorem leaf_mem (hr : r.Ok rt S) (hS : fsz ≤ S) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S c P g st)
    (hc0 : c.rs[0]? = some (17, fsz + 8)) {Sy : SState} {d' : MachineData}
    (hm : Match (c.envAt r.k g st.data) Sy d') {lim : List (Nat × Nat × Nat)}
    (hlim : lim = [(0, 0, fsz)] ∨ lim = []) (hw : writesWithin Sy lim = true) :
    SameOutside st.data.dmem d'.dmem (scratchRet r.m0 S) ∧ Kept st.data.dmem d'.dmem ∧
      d'.df = st.data.df := by
  refine ⟨(hm.sameOutside_within hA.wf hw).mono fun a ha => ?_, hm.kept_ro hA.wf, hm.df⟩
  rcases hlim with rfl | rfl
  · exact lim0_scratch hr.2 hS hA hc0 ha
  · obtain ⟨q, hq, -⟩ := ha
    cases hq

/-- `PLoop` for new ghosts that agree on what it reads, in memory that a leaf writing the frame
alone left. -/
theorem ploop_leaf (hr : r.Ok rt S) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S c P g st) (hc0 : c.rs[0]? = some (17, fsz + 8)) {Sy : SState} {d' : MachineData}
    (hm : Match (c.envAt r.k g st.data) Sy d') {lim : List (Nat × Nat × Nat)}
    (hlim : lim = [(0, 0, fsz)] ∨ lim = []) (hw : writesWithin Sy lim = true) {cj w : Nat}
    {ns : List FNode} {g' : Nat → BitVec 64} (h : PLoop rt r cj w ns g' st.data) :
    PLoop rt r cj w ns g' d' := by
  obtain ⟨hs, hk, hdf⟩ := leaf_mem hr hS hA hc0 hm hlim hw
  exact ploop_stack hr h hs hk hdf fun _ h => h

/-- The loop's ghosts. -/
def loopGhosts : List Nat := blkGhosts ++ [67, 69, 70, 71, 72, 74]

theorem ploop_ghosts {cj w : Nat} {ns : List FNode} {g g' : Nat → BitVec 64} {d : MachineData}
    (hg : ∀ j ∈ loopGhosts, g' j = g j) (h : PLoop rt r cj w ns g d) : PLoop rt r cj w ns g' d := by
  have e : ∀ j, j ∈ loopGhosts → g' j = g j := hg
  obtain ⟨hb, h1, h2, h3, h4, h5, h6, hm, h7, h8⟩ := h
  refine ⟨blkG_ghosts (fun j hj => e j (List.mem_append_left _ hj)) hb, h1, ?_, ?_, h4, h5, ?_, ?_, ?_,
    h8⟩
  · rw [e 67 (by decide)]; exact h2
  · rw [e 72 (by decide), e 31 (by decide)]; exact h3
  · rw [e 74 (by decide), e 31 (by decide)]; exact h6
  · rw [e 69 (by decide), e 70 (by decide), e 71 (by decide)]; exact hm
  · rw [e 71 (by decide)]; exact h7

/-! ## The block's start -/

/-- **From `chunk` to `H`**: the empty map, no word consumed. -/
theorem chunk_to_H (hr : r.Ok rt S) (hS : fsz ≤ S) {cj : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S chunk (PChunk rt r cj) g st) :
    Eventually (step1 Host.exe) (r.In S H (PH rt r cj (loW cj))) st := by
  obtain ⟨hb, hcj, h67, h68⟩ := hA.p
  obtain ⟨hn0, hn⟩ := n_bounds hb
  have hlo := lo_lt hcj
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wChunk ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := chunk.envAt r.k g st.data
  have hX : 16 * r.prog.length - 2 ^ 14 * cj < 2 ^ 64 := by omega
  have ht : takeS.eval env = BitVec.ofNat 64 (min (16 * r.prog.length - 2 ^ 14 * cj) 16384) := by
    show (if CmpOp.apply .ult .W64 (g 67) (BitVec.ofNat 64 16384) = true then g 67 else
      BitVec.ofNat 64 16384) = _
    rw [h67]; exact take_eval hX
  have hmin : min (16 * r.prog.length - 2 ^ 14 * cj) 16384 < 2 ^ 32 := by omega
  have hhi : hiW r.prog.length cj = 2 ^ 14 * cj + min (16 * r.prog.length - 2 ^ 14 * cj) 16384 := by
    simp only [hiW]; omega
  refine .done _ ⟨_, hA.next (B := H) hm hpc (σ := σC) (p := 11) (lim := [(0, 0, fsz)]) ok_chunk
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
      .inr) ?_⟩
  refine ⟨[], ploop_leaf hr hS hA rfl hm (.inl rfl) ww_chunk ?_⟩
  refine ⟨blkG_ghosts (fun j hj => ?_) hb, hcj, ?_, ?_, le_rfl, by simp only [hiW, loW]; omega, ?_,
    .inl ⟨rfl, rfl, rfl⟩, by show (BitVec.ofNat 64 0).toNat ≤ _; simp, fun n hn => by cases hn⟩
  · simp only [blkGhosts, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · show BinOp.apply .sub .W64 (g 67) (takeS.eval env) = _
    have he : 16 * r.prog.length - 2 ^ 14 * cj - min (16 * r.prog.length - 2 ^ 14 * cj) 16384 =
        16 * r.prog.length - 2 ^ 14 * (cj + 1) := by omega
    rw [sub64, ht, h67, ofNat_sub_ofNat (by omega), he]
  · show BinOp.apply .add .W64 (g 68) (BinOp.apply .mul .W64
      (UnOp.apply .trunc .W32 (takeS.eval env)) (BitVec.ofNat 64 8)) = _
    have htr : (BitVec.ofNat 64 (min (16 * r.prog.length - 2 ^ 14 * cj) 16384)).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hmin
    have he : 8 * (2 ^ 14 * cj) + min (16 * r.prog.length - 2 ^ 14 * cj) 16384 * 8 =
        8 * hiW r.prog.length cj := by rw [hhi]; omega
    rw [add64, mul64, ht, trunc32 _ htr, ← BitVec.ofNat_mul, h68, BitVec.add_assoc,
      ← BitVec.ofNat_add, he]
    rfl
  · show g 68 = g 31 + _
    rw [h68]

/-! ## Between two words -/

/-- **`H`**: the block's end (`coll`), or a word left (`W`). -/
theorem H_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S H (PH rt r cj w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ r.In S coll (PColl rt r cj) st' ∨
      (w < hiW r.prog.length cj ∧ r.In S W (PW rt r cj w) st')) st := by
  obtain ⟨ns, hP⟩ := hA.p
  have hP0 := hP
  obtain ⟨hb, hcj, h67, h72, hlo, hhi, h74, hmap, hlen, hvo⟩ := hP0
  obtain ⟨hn0, hn⟩ := n_bounds hb
  have hhi' : hiW r.prog.length cj ≤ 16 * r.prog.length := Nat.min_le_left _ _
  have heq : (g 74 == g 72) = decide (w = hiW r.prog.length cj) := by
    rw [h74, h72]
    by_cases h : w = hiW r.prog.length cj
    · subst h; simp
    · rw [decide_eq_false h]
      exact beq_false_of_ne fun he => h ((addr_eq_iff (by omega) (by omega)).mp he)
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wH ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the block's end
    have hc1 : CmpOp.apply .eq .W64 (g 74) (g 72) = true := hc.1
    rw [eq64, heq] at hc1
    have hw : w = hiW r.prog.length cj := of_decide_eq_true hc1
    subst hw
    refine .done _ (.inl ⟨_, hA.next (B := coll) hm hpc (σ := []) (p := 11) (lim := []) ok_Hcoll
      (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr) ?_⟩)
    obtain ⟨hb', h1, h2, h3, -, -, -, hm', h7, -⟩ := ploop_leaf hr hS hA rfl hm (.inr rfl) ww_H hP
    exact pColl_of hb' h1 h2 h3 hm' h7
  · -- a word left
    have hc1 : CmpOp.apply .eq .W64 (g 74) (g 72) = false := hc.1
    rw [eq64, heq] at hc1
    have hw : w < hiW r.prog.length cj := by
      have := of_decide_eq_false hc1
      omega
    have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
    refine .done _ (.inr ⟨hw, _, hA.next (B := W) hm hpc (σ := σHW) (p := 11) (lim := []) ok_HW
      ?_ (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr) ?_⟩)
    · refine fresh_blk hr.2 hS hA (by decide +kernel) (B := W) rfl (by decide) (fun j hj => ?_) hrt
        List.mem_cons_self (o := 8 * w) (n := 8) (by simp only; omega) (by decide) ?_
        (hm.kept_ro hA.wf)
      · interval_cases j <;> rfl
      · show some (g 74, 8) = _
        rw [h74]
    · refine ⟨ns, ploop_ghosts (g := g) (fun j hj => ?_) (ploop_leaf hr hS hA rfl hm (.inr rfl) ww_H hP),
        hw⟩
      simp only [loopGhosts, blkGhosts, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> rfl


/-! ## A word -/

/-- The word's region's base, the next word's address. -/
theorem W_next {g : Nat → BitVec 64} {d : MachineData} :
    (Sym.ptr 11 8).eval (W.envAt r.k g d) = g 74 + BitVec.ofNat 64 8 := by
  show (W.envAt r.k g d).base 11 + BitVec.ofInt 64 8 = _
  rw [Env.base_eq (env := W.envAt r.k g d) (b := g 74) (n := 8) rfl]
  rfl

/-- **`W`**: a zero word, then the block's end (`coll`) or the next word (`W`); a key (`K`). -/
theorem W_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S W (PW rt r cj w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ r.In S coll (PColl rt r cj) st' ∨
      r.In S W (PW rt r cj (w + 1)) st' ∨ r.In S K (PK rt r cj (w + 1)) st') st := by
  obtain ⟨ns, hP, hw⟩ := hA.p
  have hP0 := hP
  obtain ⟨hb, hcj, h67, h72, hlo, hhi, h74, hmap, hlen, hvo⟩ := hP0
  obtain ⟨hn0, hn⟩ := n_bounds hb
  have hhi' : hiW r.prog.length cj ≤ 16 * r.prog.length := Nat.min_le_left _ _
  have hnext : (Sym.ptr 11 8).eval (W.envAt r.k g st.data) =
      g 31 + BitVec.ofNat 64 (8 * (w + 1)) := by
    rw [W_next, h74, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  have heq : (g 31 + BitVec.ofNat 64 (8 * (w + 1)) == g 72) =
      decide (w + 1 = hiW r.prog.length cj) := by
    rw [h72]
    by_cases h : w + 1 = hiW r.prog.length cj
    · rw [h]; simp
    · rw [decide_eq_false h]
      exact beq_false_of_ne fun he => h ((addr_eq_iff (by omega) (by omega)).mp he)
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hg : ∀ σ : List (Nat × Sym), (∀ j ∈ blkGhosts ++ [67, 69, 70, 71, 72], σ.lookup j = none) →
      ∀ j ∈ blkGhosts ++ [67, 69, 70, 71, 72], gOf σ (W.envAt r.k g st.data) j = g j :=
    fun σ h j hj => Coll.gOf_none (h j hj)
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wW ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · -- a zero word, the block's end
    have hc1 : CmpOp.apply .eq .W64 ((Sym.ptr 11 8).eval (W.envAt r.k g st.data)) (g 72) = true := hc.1
    rw [eq64, hnext, heq] at hc1
    have hw1 : w + 1 = hiW r.prog.length cj := of_decide_eq_true hc1
    refine .done _ (.inl ⟨_, hA.next (B := coll) hm hpc (σ := []) (p := 11) (lim := []) ok_Wcoll
      (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr) ?_⟩)
    obtain ⟨hb', h1, h2, h3, -, -, -, hm', h7, -⟩ := ploop_leaf hr hS hA rfl hm (.inr rfl) ww_W0 hP
    exact pColl_of hb' h1 h2 h3 hm' (by
      show (g 71).toNat ≤ _
      simp only [loW] at hlo hlen ⊢; omega)
  · -- a zero word, the next
    have hc1 : CmpOp.apply .eq .W64 ((Sym.ptr 11 8).eval (W.envAt r.k g st.data)) (g 72) = false := hc.1
    rw [eq64, hnext, heq] at hc1
    have hw1 : w + 1 < hiW r.prog.length cj := by
      have := of_decide_eq_false hc1
      omega
    refine .done _ (.inr (.inl ⟨_, hA.next (B := W) hm hpc (σ := σWW) (p := 11) (lim := []) ok_WW
      ?_ (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr) ?_⟩))
    · refine fresh_blk hr.2 hS hA (by decide +kernel) (B := W) rfl (by decide) (fun j hj => ?_) hrt
        List.mem_cons_self (o := 8 * (w + 1)) (n := 8) (by simp only; omega) (by decide) ?_
        (hm.kept_ro hA.wf)
      · interval_cases j <;> rfl
      · show some ((Sym.ptr 11 8).eval (W.envAt r.k g st.data), 8) = _
        rw [hnext]
    · exact ⟨ns, ploop_next (ploop_leaf hr hS hA rfl hm (.inr rfl) ww_W0 hP) hw
        (hg σWW (by decide)) hnext, hw1⟩
  · -- a key
    refine .done _ (.inr (.inr ⟨_, hA.next (B := K) hm hpc (σ := σWK) (p := 11) (lim := []) ok_WK
      (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr) ?_⟩))
    refine ⟨ns, ploop_next (ploop_leaf hr hS hA rfl hm (.inr rfl) ww_W1 hP) hw (hg σWK (by decide))
      hnext, by simp only [loW] at hlo ⊢; omega, ?_, hvo.mono (by omega)⟩
    rw [hg σWK (by decide) 71 (by decide)]
    simp only [loW] at hlo hlen ⊢
    omega

end

/-! ## The blocks loop -/

/-- **`Program::new`'s blocks loop builds block `cj`'s map** (W4), given a key's insert. -/
theorem chunk_step_of [Host] {rt : Runtime} {S : Nat} (hins : InsertStep rt S) (hS : fsz ≤ S) :
    ChunkStep rt S := by
  intro r hr cj g st hA
  have key : ∀ b w, hiW r.prog.length cj - w ≤ b →
      (∀ g st, r.At S W (PW rt r cj w) g st → Eventually (step1 Host.exe)
        (fun st ↦ AtAllocFailure st ∨ r.In S coll (PColl rt r cj) st) st) ∧
      (∀ g st, r.At S H (PH rt r cj w) g st → Eventually (step1 Host.exe)
        (fun st ↦ AtAllocFailure st ∨ r.In S coll (PColl rt r cj) st) st) := by
    intro b
    induction b with
    | zero =>
      intro w hb
      have hW : ∀ g st, r.At S W (PW rt r cj w) g st → Eventually (step1 Host.exe)
          (fun st ↦ AtAllocFailure st ∨ r.In S coll (PColl rt r cj) st) st := by
        intro g st hA
        obtain ⟨-, -, hw⟩ := hA.p
        omega
      refine ⟨hW, fun g st hA => Eventually.bind (H_step hr hS hA) fun st1 h1 => ?_⟩
      rcases h1 with hc | ⟨-, g1, hW1⟩
      · exact .done _ (.inr hc)
      · exact hW g1 st1 hW1
    | succ b ih =>
      intro w hb
      have hW : ∀ g st, r.At S W (PW rt r cj w) g st → Eventually (step1 Host.exe)
          (fun st ↦ AtAllocFailure st ∨ r.In S coll (PColl rt r cj) st) st := by
        intro g st hA
        obtain ⟨-, -, hw⟩ := hA.p
        refine Eventually.bind (W_step hr hS hA) fun st1 h1 => ?_
        rcases h1 with hc | ⟨g1, hW1⟩ | ⟨g1, hK⟩
        · exact .done _ (.inr hc)
        · exact (ih (w + 1) (by omega)).1 g1 st1 hW1
        · refine Eventually.bind (hins r hr cj (w + 1) g1 st1 hK) fun st2 h2 => ?_
          rcases h2 with hs | ⟨g2, hH⟩
          · exact .done _ (.inl hs)
          · exact (ih (w + 1) (by omega)).2 g2 st2 hH
      refine ⟨hW, fun g st hA => Eventually.bind (H_step hr hS hA) fun st1 h1 => ?_⟩
      rcases h1 with hc | ⟨-, g1, hW1⟩
      · exact .done _ (.inr hc)
      · exact hW g1 st1 hW1
  refine Eventually.bind (chunk_to_H hr hS hA) fun st1 ⟨g1, hH⟩ => ?_
  exact (key _ (loW cj) le_rfl).2 g1 st1 hH

end

#guard_axioms chunk_step_of

end ProverX64V3Clmul.Shim.ProgramNew.Chunk
