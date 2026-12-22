module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Win
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# The segment worker (x86-64): `start(a)`'s cursors

- `laneW_eval`, `oneW_eval`, `cur_of_win`: the value a loop writes at entry `i` is `start(a)`'s
  cursor `i` (`curAt`);
- `aliases_loop`: a loop cut's aliases;
- `alloc1_step`: after `malloc` of the block, a stop on a null pointer, else the vector loop (eight
  cursors or more) or the scalar loop from entry `0`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

/-! ## Values -/

section
variable [Kraken.Labels]

theorem laneW_eval (E : Env) (o : Nat) :
    (laneW o).eval E = E.load 16 o 8 + E.load 15 o 8 * (E.vars 30 + 18446744073709551614#64) := by
  have h32 : (BitVec.toNat (low Width.W8 32#64) &&& shiftMask Width.W64) = 32 := by decide
  simp only [laneW, mask32, kS, Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount, h32]
  have hs : ∀ x : BitVec 64, x.ushiftRight 32 = x >>> 32 := fun _ ↦ rfl
  simp only [hs]
  rw [lane_mul, BitVec.add_comm]

theorem oneW_eval (E : Env) :
    oneW.eval E = E.load 16 0 8 + E.load 15 0 8 * (E.vars 30 + 18446744073709551614#64) := by
  simp only [oneW, kS, Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem gOf_none {σ : List (Nat × Sym)} {j : Nat} (h : σ.lookup j = none) (env : Env) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none]
  rfl

theorem gOf_some {σ : List (Nat × Sym)} {j : Nat} {e : Sym} (h : σ.lookup j = some e) (env : Env) :
    gOf σ env j = e.eval env := by
  simp only [gOf, sv, h, Option.getD_some]

theorem eval_addv (E : Env) (p : Nat) (s : Sym) :
    (Sym.bin .add .W64 (.var p) s).eval E = E.vars p + s.eval E := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem eval_addm8 (E : Env) (s i : Sym) :
    (Sym.bin .add .W64 s (.bin .mul .W64 i (.lit 8))).eval E = s.eval E + i.eval E * 8#64 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- The count tested against `8` (`cmp $8, %r`). -/
theorem cond_ge8 {E : Env} {j n : Nat} (hj : E.vars j = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    {b : Bool} (h : (SBool.cmp .ult .W64 (.var j) (.lit 8)).not.eval E = b) :
    8 ≤ n ↔ b = true := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hj, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn] at h
  subst h
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
  rfl

end

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

/-- **The value a loop writes** at entry `i0 + j`: the windows of the steps and the cursors at
entry `i0`, `k = a`, read as at the entry; `start(a)`'s cursor. -/
theorem cur_of_win (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d : MachineData} (h : Mid c cc σ' bl xb F d)
    (hcc : cc < c.hi) {E : Env} (hm0 : E.mem0 = d.dmem) {i0 : Nat}
    (h15 : E.base 15 = c.hd.ptr + BitVec.ofNat 64 (8 * i0))
    (h16 : E.base 16 = c.hc.ptr + BitVec.ofNat 64 (8 * i0))
    (h30 : E.vars 30 = BitVec.ofNat 64 (c.ka cc)) {j : Nat} (hj : i0 + j < c.nn) :
    E.load 16 (8 * j) 8 + E.load 15 (8 * j) 8 * (E.vars 30 + 18446744073709551614#64) =
      curAt c (c.ka cc) (i0 + j) := by
  have hcl : i0 + j < c.p.at2.cursors.length := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
  have hdl : i0 + j < c.p.dcur.length := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
  have hlen : c.hi < c.bs.length := he.hi
  have a2 : 2 ≤ c.ka cc := he.two cc (by omega)
  have ea : ∀ (p : BitVec 64), p + BitVec.ofNat 64 (8 * i0) + BitVec.ofNat 64 (8 * j) =
      p + BitVec.ofNat 64 (8 * (i0 + j)) := fun p ↦ by rw [addr_add, Nat.mul_add]
  have w16 := h.word he hcc Call.hc_mem (o := 8 * (i0 + j))
    (show 8 * (i0 + j) + 8 ≤ 8 * c.p.at2.cursors.length by omega) (he.pred.cursor _ hcl)
  have w15 := h.word he hcc Call.hd_mem (o := 8 * (i0 + j))
    (show 8 * (i0 + j) + 8 ≤ 8 * c.p.dcur.length by omega) (he.pred.dcur _ hdl)
  rw [← ea, ← h16, ← hm0] at w16
  rw [← ea, ← h15, ← hm0] at w15
  rw [load_of rfl w16, load_of rfl w15, h30, sub2_val a2, cur_val]
  simp only [curAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl,
    List.getElem?_eq_getElem hdl, Option.getD_some]

omit [GPowTable T] [SharedGPowTable T] in
/-- **A loop cut's aliases**: the bounds' windows, and the loop's windows (`more`). -/
theorem aliases_loop {B : Cut2} {more : List (Sym × Nat × Int)}
    (hal : B.aliases = [bwinA, bwinA1] ++ more) {g : Nat → BitVec 64} {cc : Nat}
    (hg : Ghosts c g cc) {env : Env} (h10 : env.regions[10]? = some (g 25, 16))
    (hv : ∀ j, env.vars j = g j)
    (hmore : ∀ q ∈ more, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2) :
    ∀ q ∈ B.aliases, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hal, List.mem_append] at hq
  rcases hq with hq | hq
  · exact aliases_head hg h10 hv q hq
  · exact hmore q hq

end

/-! ## The cursors' count -/

/-- A mask of the bits `m` to `k - 1` keeps the multiple of `2 ^ m` below. -/
theorem and_mask (x k m : Nat) (hm : m ≤ k) (hx : x < 2 ^ k) :
    x &&& (2 ^ k - 2 ^ m) = 2 ^ m * (x / 2 ^ m) := by
  have hs : 2 ^ k - 2 ^ m = 2 ^ m * (2 ^ (k - m) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_cancel' hm]
  rw [hs]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases hi : m ≤ i
  · rw [Nat.sub_add_cancel hi]
    by_cases hk : i < k
    · simp [hi, show i - m < k - m by omega]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [hi]

section
variable [Kraken.Labels] {E : Env} {n : Nat}

theorem eval_n8 (h : E.vars 39 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    (n8S.eval E).toNat = 8 * n := by
  show (BinOp.apply .mul .W64 (E.vars 39) (BitVec.ofNat 64 8)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, h, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show 8 % 2 ^ 64 = 8 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- `64 ⌊n / 8⌋`, the first vector loop's end byte offset. -/
theorem eval_endS (h : E.vars 39 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    endS.eval E = BitVec.ofNat 64 (64 * (n / 8)) := by
  show BinOp.apply .and .W64 (n8S.eval E) (BitVec.ofNat 64 9223372036854775744) = _
  have h8 := eval_n8 h hn
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, h8, BitVec.toNat_ofNat]
  rw [show 9223372036854775744 % 2 ^ 64 = 2 ^ 63 - 2 ^ 6 from rfl,
    and_mask _ _ _ (by decide) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- `8 ⌊n / 8⌋`, the vector loops' end index. -/
theorem eval_nFloor (h : E.vars 39 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    nFloorS.eval E = BitVec.ofNat 64 (8 * (n / 8)) := by
  show BinOp.apply .and .W64 (E.vars 39) (BitVec.ofNat 64 1152921504606846968) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, h, BitVec.toNat_ofNat]
  rw [show 1152921504606846968 % 2 ^ 64 = 2 ^ 60 - 2 ^ 3 from rfl,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), and_mask _ _ _ (by decide) hn,
    show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]

/-- An inequality test (`cmp`, `jne`). -/
theorem cond_neq {a b : Sym} {bb : Bool} (h : (SBool.cmp .eq .W64 a b).not.eval E = bb) :
    a.eval E = b.eval E ↔ bb = false := by
  simp only [SBool.eval, CmpOp.apply, low_W64] at h
  subst h
  simp

end

/-! ## Writes of a loop's leaf -/

/-- **A word a leaf writes**: 8 bytes at `o` of region `r`, as `findWrite` finds them. -/
theorem word_of_write [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {r o : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + 8 ≤ sz) {v : Sym}
    (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
  ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf (hm.bytesAt_write hb hle hw)

/-- `m` entries and `n` more are `m + n`. -/
theorem Filled.ext {c : Call T} {d : DataMem} {b : BitVec 64} {k m n : Nat} (h : Filled c d b k m)
    (hn : ∀ j < n, WordAt d (b + BitVec.ofNat 64 (8 * (m + j))) 8 (curAt c k (m + j)).toNat) :
    Filled c d b k (m + n) := fun i hi ↦ by
  by_cases him : i < m
  · exact h i him
  · have := hn (i - m) (by omega)
    rwa [show m + (i - m) = i by omega] at this

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

/-- **A block's first entries stay** under a loop leaf's writes: the frame and the block's window
past them. -/
theorem filled_leaf (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d d' : MachineData} (h : Mid c cc σ' bl xb F d)
    {blk : BitVec 64} (hq : (blk, c.blk) ∈ xb) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8)) {o sz : Nat}
    (h17 : env.regions[17]? = some (blk + BitVec.ofNat 64 o, sz)) (hle : o + sz ≤ c.blk)
    (hs : SameOutside d.dmem d'.dmem (InLim env [(0, 0, frameSize), (17, 0, sz)])) {k m : Nat}
    (hm : 8 * m ≤ o) (hf : Filled c d.dmem blk k m) : Filled c d'.dmem blk k m := by
  have hq' : (blk, c.blk) ∈ xb ++ doneBlocks bl c.lo cc := List.mem_append_left _ hq
  have hnw := (h.rt.handed _ hq').2.1
  unfold NoWrap at hnw
  simp only at hnw
  refine hf.keep fun i hi ↦ hs _ fun hin ↦ ?_
  have hib : i < c.blk := by omega
  rcases inLim_win hin with hin | ⟨b, n, hb, j, hj, hje⟩
  · obtain ⟨-, hr⟩ := frame_write he h0 hin
    obtain ⟨t, ht, hte⟩ := inRange_addr hr
    exact Fr.heapish_not_clean (h.rt.heapish hq' i hib) he.ok.frame_clean ht hte
  · rw [h17] at hb
    cases hb
    have := congrArg BitVec.toNat hje
    rw [toNat_add_ofNat _ _ (by omega), addr_add, toNat_add_ofNat _ _ (by omega)] at this
    omega

end

/-! ## After the first `malloc` -/

theorem vec1_rs : vec1.rs = entryRs ++ envRs ++ winRs 44 64 := rfl
theorem one1_rs : one1.rs = entryRs ++ envRs ++ winRs 50 8 := rfl
theorem vec2_rs : vec2.rs = entryRs ++ envRs ++ winRs 54 64 := rfl
theorem one2_rs : one2.rs = entryRs ++ envRs ++ winRs 58 8 := rfl

variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **After `malloc` of `start(a)`'s block**: a stop on a null pointer; else `start(a)`'s vector
loop from its start with eight cursors or more, its scalar loop with fewer. -/
theorem alloc1_step (hp : Placed code k) (he : c.Entry) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize c.Out (heap c 2) alloc1 (Pa1 c) g st) :
    Goal k c 2 g st := by
  obtain ⟨cc, xb, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hpg, hlg, hpos, hblk⟩ := hA.p
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨hokV, hcvV, hokO, hcvO⟩ := ok_alloc1
  have r0 := (ok_loop1).1
  set E := alloc1.envAt k g st.data with hE
  have h0 := region0 (B := alloc1) rfl hA
  have hn60 := hpg.nlt
  have hn64 : c.nn < 2 ^ 64 := by omega
  have hk : ∀ {d : MachineData} {S : SState}, Match E S d → Kept st.data.dmem d.dmem :=
    fun hm ↦ hm.kept_ro hA.wf
  refine At2.walk hp hA wAlloc1 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact (stop_leaf hp (B := alloc1) rfl hA hm r0 (by decide) hpc).mono fun _ h ↦ .inl (.inr h)
  all_goals
    have h40 : g 40 ≠ 0 := fun h0' ↦ absurd ((nz_eval (E := E) (x := .var 40) (n := 0)
      (by show g 40 = _; rw [h0']; rfl) (by decide)).symm.trans hc.2.1) (by decide)
    have hxb : xb = [(g 40, c.blk)] := by
      rcases hblk with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h h40
      · exact h
    subst hxb
  · -- the vector loop from byte offset 0
    have hm : Match E wAlloc1.S1 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + vec1.i) := hpc
    set σ := ((41, .var 40) :: byteσB 40 (.lit 0) : List (Nat × Sym)) with hσ
    have hK : KeepsG σ = true := rfl
    have hkeep := gOf_keep hK E
    set g' := gOf σ E with hg'
    have k' : ∀ j, σ.lookup j = none → g' j = g j := fun j h ↦ gOf_none h E
    have g41 : g' 41 = g 40 := rfl
    have g43 : g' 43 = 0#64 := rfl
    have g44 : g' 44 = c.hd.ptr + BitVec.ofNat 64 0 := by
      show E.vars 47 + 0#64 = _; rw [show E.vars 47 = g 47 from rfl, hlg.steps]
    have g45 : g' 45 = c.hc.ptr + BitVec.ofNat 64 0 := by
      show E.vars 48 + 0#64 = _; rw [show E.vars 48 = g 48 from rfl, hlg.curs]
    have g46 : g' 46 = g' 41 + BitVec.ofNat 64 0 := rfl
    have h8 : 8 ≤ c.nn := (cond_ge8 (E := E) (j := 39) hpg.n hn64 hc.1).mpr rfl
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hbg2 : BaseG c g' := hbg.keep hkeep
    have hpg' : PredG c g' := ⟨(k' 39 rfl).trans hpg.n, hpg.nlt, (k' 108 rfl).trans hpg.nf,
      (k' 109 rfl).trans hpg.dnf, (k' 110 rfl).trans hpg.fp, (k' 111 rfl).trans hpg.stride⟩
    have hlg' : LoopG c g' := ⟨(k' 47 rfl).trans hlg.steps, (k' 48 rfl).trans hlg.curs⟩
    have hw : WinOk c g' 44 64 (g' 41) 0 :=
      ⟨⟨g44, g45, g46⟩, by simp only [Call.blk]; omega, by decide⟩
    have hmid' := hmid.leaf he hlo hhi (hk hm) h0 (hm.sameOutside_within hA.wf (edgeOk2_within hokV))
    have hP : Pv1 c g' st'.data :=
      ⟨cc, ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, by rw [g41]; exact hmid'⟩, hpg', hlg', h8,
        by rw [g41]; exact h40, by rw [g43]; rfl, by rw [g43]; simp; omega,
        by rw [g43]; exact hw.win, by rw [g43]; intro i hi; simp at hi⟩
    have hB : At2 k c.m0 frameSize c.Out (heap c 3) vec1 (Pv1 c) g' st' :=
      hA.next hm hpc hokV
        (fresh_win he vec1_rs rfl rfl hbg2 hg2 hhi hw hmid'.rt (List.mem_singleton_self _)
          hmid'.kept)
        (aliases_loop (B := vec1) rfl hg2 rfl (fun _ ↦ rfl) fun q hq ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          have z : BitVec.ofInt 64 0 = 0#64 := rfl
          rcases hq with rfl | rfl | rfl
          · rw [Env.base_eq (win_get vec1_rs g' (i := 0) (by decide)), eval_addv]
            show g' 47 + g' 43 = g' 44 + _
            rw [g43, g44, k' 47 rfl, hlg.steps, z]; simp only [BitVec.add_zero]
          · rw [Env.base_eq (win_get vec1_rs g' (i := 1) (by decide)), eval_addv]
            show g' 48 + g' 43 = g' 45 + _
            rw [g43, g45, k' 48 rfl, hlg.curs, z]; simp only [BitVec.add_zero]
          · rw [Env.base_eq (win_get vec1_rs g' (i := 2) (by decide)), eval_addv]
            show g' 41 + g' 43 = g' 46 + _
            rw [g43, g46, z]; simp only [BitVec.add_zero])
        (fun q hq ↦ by
          simp only [vec1, List.mem_singleton] at hq
          subst hq
          show (g' 39).toNat < _
          rw [hpg'.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
          exact hn60)
        (covered_cov (fun _ _ ↦ rfl) hcvV fun _ h ↦ h) hP
    exact .done _ (.inr ⟨3, _, hB, μ_lt (by decide) (by decide) (by decide) (by decide)
      (by decide) (hkeep 26 (by decide))⟩)
  · -- the scalar loop from entry 0
    have hm : Match E wAlloc1.S2 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + one1.i) := hpc
    set σ := ((41, .var 40) :: (49, .lit 0) :: winσ (.var 47) (.var 48) (.var 40) 50 (.lit 0) :
      List (Nat × Sym)) with hσ
    have hK : KeepsG σ = true := rfl
    have hkeep := gOf_keep hK E
    set g' := gOf σ E with hg'
    have k' : ∀ j, σ.lookup j = none → g' j = g j := fun j h ↦ gOf_none h E
    have g41 : g' 41 = g 40 := rfl
    have g49 : g' 49 = 0#64 := rfl
    have z8 : ∀ x : BitVec 64, x + 0#64 * 8#64 = x + BitVec.ofNat 64 (8 * 0) := fun _ ↦ rfl
    have g50 : g' 50 = c.hd.ptr + BitVec.ofNat 64 (8 * 0) := by
      show E.vars 47 + 0#64 * 8#64 = _; rw [show E.vars 47 = g 47 from rfl, hlg.steps]; rfl
    have g51 : g' 51 = c.hc.ptr + BitVec.ofNat 64 (8 * 0) := by
      show E.vars 48 + 0#64 * 8#64 = _; rw [show E.vars 48 = g 48 from rfl, hlg.curs]; rfl
    have g52 : g' 52 = g' 41 + BitVec.ofNat 64 (8 * 0) := z8 _
    have h8 : c.nn < 8 := Nat.lt_of_not_le fun h ↦
      absurd ((cond_ge8 (E := E) (j := 39) hpg.n hn64 hc.1).mp h) (by decide)
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hbg2 : BaseG c g' := hbg.keep hkeep
    have hpg' : PredG c g' := ⟨(k' 39 rfl).trans hpg.n, hpg.nlt, (k' 108 rfl).trans hpg.nf,
      (k' 109 rfl).trans hpg.dnf, (k' 110 rfl).trans hpg.fp, (k' 111 rfl).trans hpg.stride⟩
    have hlg' : LoopG c g' := ⟨(k' 47 rfl).trans hlg.steps, (k' 48 rfl).trans hlg.curs⟩
    have hw : WinOk c g' 50 8 (g' 41) (8 * 0) :=
      ⟨⟨g50, g51, g52⟩, by simp only [Call.blk]; omega, by decide⟩
    have hmid' := hmid.leaf he hlo hhi (hk hm) h0 (hm.sameOutside_within hA.wf (edgeOk2_within hokO))
    have hP : Po1 c g' st'.data :=
      ⟨cc, ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, by rw [g41]; exact hmid'⟩, hpg', hlg',
        by rw [g41]; exact h40, by rw [g49]; simpa using hpos,
        by rw [g49]; exact hw.win, by rw [g49]; intro i hi; simp at hi⟩
    have hB : At2 k c.m0 frameSize c.Out (heap c 4) one1 (Po1 c) g' st' :=
      hA.next hm hpc hokO
        (fresh_win he one1_rs rfl rfl hbg2 hg2 hhi hw hmid'.rt (List.mem_singleton_self _)
          hmid'.kept)
        (aliases_loop (B := one1) rfl hg2 rfl (fun _ ↦ rfl) fun q hq ↦ by
          simp only [winAl, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · rw [Env.base_eq (win_get one1_rs g' (i := 0) (by decide)), at8, eval_addm8]
            show g' 47 + g' 49 * 8#64 = g' 50 + _
            rw [g49, g50, k' 47 rfl, hlg.steps]; simp only [BitVec.zero_mul, BitVec.add_zero, Nat.mul_zero,
              show BitVec.ofInt 64 0 = 0#64 from rfl]
          · rw [Env.base_eq (win_get one1_rs g' (i := 1) (by decide)), at8, eval_addm8]
            show g' 48 + g' 49 * 8#64 = g' 51 + _
            rw [g49, g51, k' 48 rfl, hlg.curs]; simp only [BitVec.zero_mul, BitVec.add_zero, Nat.mul_zero,
              show BitVec.ofInt 64 0 = 0#64 from rfl]
          · rw [Env.base_eq (win_get one1_rs g' (i := 2) (by decide)), at8, eval_addm8]
            show g' 41 + g' 49 * 8#64 = g' 52 + _
            rw [g49, g52]; simp only [BitVec.zero_mul, BitVec.add_zero, Nat.mul_zero,
              show BitVec.ofInt 64 0 = 0#64 from rfl])
        (fun q hq ↦ by
          simp only [one1, List.mem_singleton] at hq
          subst hq
          show (g' 39).toNat < _
          rw [hpg'.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
          exact hn60)
        (covered_cov (fun _ _ ↦ rfl) hcvO fun _ h ↦ h) hP
    exact .done _ (.inr ⟨4, _, hB, μ_lt (by decide) (by decide) (by decide) (by decide)
      (by decide) (hkeep 26 (by decide))⟩)

end

end ProverX64V3Clmul.Execute.SegRun.Worker
