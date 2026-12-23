module

public import ProverAsm.Bus.X64.Balance.Build.Walks
public import ProverAsm.Bus.X64.Balance.Steps.First
public import ProverAsm.Commit.X64.LeafHash.Basic

/-!
# `prove_balance`'s levels (1195 to 1584): the steps

From `c1195` to the shapes' scan (`c1584`) the code allocates the six levels' buffers and keeps the blocks' `Vec` in
the frame. Every cut of the levels (`levCuts`) carries `QL M oj`: the blocks' `Vec` (`QV`: its buffer `p` in a block
of `L`, its `ks.length` blocks, ghosts 1082, 1083 and 1002) with the facts `M` on the buffer's memory, and at a
call's cut the size in RDI's ghost nonzero. `M` is what part B reads of the blocks (at the union, its `LBsAt`): it
holds where memory agrees on the blocks' bytes, in more blocks, and gives each block's `kappa` and `rows`
(`BufInv`).

- `lev_leaf`: a leaf that `leafL` checks is a panic (`stop_leaf`), an edge to a later cut of the levels or to the
  scan's head (`edge_step`), or the call of `__rust_alloc` back at a later cut (`alloc_stepB`, `RustAllocSpec`);
- `scanM`, `scanM_of`: the least such `M`, part B's scan of the buffer from block 0, which the blocks' mapped bytes
  give for any buffer in a block of `L` (`usizeAt_of_mapped`: 8 mapped bytes are a `usize`);
- `lev_run`: by induction on `1584 - A.i`, from any cut of the levels to a stop or the scan's head, with `Q1584A`:
  part B's `Q1584` at block 0, the `Vec`'s ghosts and `M`.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq add_eq mul_eq)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

@[expose] public section

/-- Facts on the memory of the blocks' buffer `p` (of `ks.length` blocks) that hold where memory agrees on the
blocks' bytes (`keep`), in more blocks (`mono`), and give the blocks' `kappa` and `rows` (`kr`). -/
structure BufInv (M : List (BitVec 64 × Nat) → DataMem → BitVec 64 → List (Nat × Nat) → Prop) : Prop where
  keep : ∀ {L d d' p ks}, (∀ q, InBlk L q → d'.get? q = d.get? q) → M L d p ks → M L d' p ks
  mono : ∀ {L L' d p ks}, (∀ x ∈ L, x ∈ L') → M L d p ks → M L' d p ks
  kr : ∀ {L d p ks}, M L d p ks → KRAt d p ks

section
variable (M : List (BitVec 64 × Nat) → DataMem → BitVec 64 → List (Nat × Nat) → Prop)

/-- **The blocks' `Vec`** in the frame: its buffer `p` (ghost 1082, `656(%rsp)`) in a block of `L`, its length
`ks.length` (1083 and 1002, `664(%rsp)` and `16(%rsp)`), `M` on the buffer's memory. -/
def QV : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ p ks, M L d.dmem p ks ∧ InL L p (88 * ks.length) ∧ g 1082 = p ∧ g 1083 = BitVec.ofNat 64 ks.length ∧
    g 1002 = BitVec.ofNat 64 ks.length

/-- **At a cut of the levels**: the blocks' `Vec`; at a call's cut, RDI's ghost `j` nonzero. -/
def QL (oj : Option Nat) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun σ L g d => QV M σ L g d ∧ ∀ j ∈ oj, g j ≠ 0

/-- **At the scan's head from the levels** (1584): part B's `Q1584` at block 0, the `Vec`'s buffer and length in
ghosts 1082 and 1083, `M` on the buffer's memory. -/
def Q1584A : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ p ks, Scan L d.dmem p ks 0 ∧ g 32 = off p (88 * 0) ∧ g 33 = off p (88 * ks.length) ∧
    g 31 = BitVec.ofNat 64 (88 * (ks.length - 0)) ∧ g 1082 = p ∧ g 1083 = BitVec.ofNat 64 ks.length ∧
    M L d.dmem p ks

end

variable {M : List (BitVec 64 × Nat) → DataMem → BitVec 64 → List (Nat × Nat) → Prop}

/-- **Eight mapped bytes are a `usize`**: the word they hold. -/
theorem usizeAt_of_mapped {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) : UsizeAt d a (wordOf d a 8) :=
  usizeAt_of_wordAt ⟨h, rfl⟩ (ProverAsm.Commit.X64.LeafHash.wordOf_lt d a le_rfl)

/-- **Part B's scan of the buffer from block 0**: the blocks' `kappa` and `rows`, the buffer in a block of `L`. -/
def scanM (L : List (BitVec 64 × Nat)) (d : DataMem) (p : BitVec 64) (ks : List (Nat × Nat)) : Prop := Scan L d p ks 0

theorem scanM_inv : BufInv scanM where
  keep hk h := Scan.keep h hk
  mono hL h := Scan.mono h hL
  kr h := h.1

/-- **The scan from the blocks' mapped bytes**: a buffer of `n` blocks in a block of `L`, `L`'s bytes mapped and
not wrapping around, holds `n` blocks' `kappa` and `rows`. -/
theorem scanM_of {L : List (BitVec 64 × Nat)} {d : DataMem} (hmap : ∀ q, InBlk L q → (d.get? q).isSome)
    (hnw : ∀ x ∈ L, NoWrap x.1 x.2) {p : BitVec 64} {n : Nat} (hL : InL L p (88 * n)) :
    ∃ ks : List (Nat × Nat), ks.length = n ∧ scanM L d p ks := by
  obtain ⟨x, hx, h1, h2⟩ := hL
  have hpw : NoWrap p (88 * n) := by have := hnw x hx; unfold NoWrap at this ⊢; omega
  have hw : ∀ o, o + 8 ≤ 88 * n → Mapped d (off p o) 8 := fun o ho t ht => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hmap _ (InL.byte ⟨x, hx, h1, h2⟩ hpw (by omega))
  let f : Nat → Nat × Nat := fun j => (wordOf d (off p (88 * j + 40)) 8, wordOf d (off p (88 * j + 48)) 8)
  refine ⟨(List.range n).map f, by simp, ⟨⟨by simpa using hpw, fun j hj => ?_⟩, ⟨x, hx, h1, by simpa using h2⟩,
    Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
  simp only [List.length_map, List.length_range] at hj
  have hg : ((List.range n).map f).getD j (0, 0) = f j := by simp [hj]
  rw [hg]
  exact ⟨usizeAt_of_mapped (hw _ (by omega)), usizeAt_of_mapped (hw _ (by omega))⟩

/-- The blocks' `Vec` in more blocks, where memory agrees on the blocks' bytes, under ghosts that read 1082, 1083
and 1002 as they were. -/
theorem QV.keep (hM : BufInv M) {σ σ' : RtState} {L L' : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : QV M σ L g d) (hL : ∀ x ∈ L, x ∈ L')
    (hk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q) (hg : ∀ j ∈ [1082, 1083, 1002], g' j = g j) :
    QV M σ' L' g' d' := by
  obtain ⟨p, ks, hm, ⟨x, hx, h1, h2⟩, h82, h83, h02⟩ := h
  exact ⟨p, ks, hM.mono hL (hM.keep hk hm), ⟨x, hL x hx, h1, h2⟩, (hg 1082 (by simp)).trans h82,
    (hg 1083 (by simp)).trans h83, (hg 1002 (by simp)).trans h02⟩

/-- A ghost that `keysOk` states. -/
theorem gOf_key [Kraken.Labels] {σ ks : List (Nat × Sym)} (h : keysOk σ ks = true) (env : Env) {j : Nat}
    {s : Sym} (hj : (j, s) ∈ ks) : gOf σ env j = s.eval env := by
  have := List.all_eq_true.mp h _ hj
  simp only [beq_iff_eq] at this
  show (sv σ j).eval env = _
  rw [this]

/-- The `Vec`'s ghosts, kept as `vecKeys` says. -/
theorem vec_kept [Kraken.Labels] {σ : List (Nat × Sym)} (h : keysOk σ vecKeys = true) (env : Env) :
    ∀ j ∈ [1082, 1083, 1002], gOf σ env j = env.vars j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro j (rfl | rfl | rfl) <;> exact gOf_key h env (s := .var _) (by simp [vecKeys])

/-- A value the conditions tested nonzero (`nzIn`) is nonzero. -/
theorem ne_of_nzIn [Kraken.Labels] {env : Env} {cs : List (SBool × Bool)} (hc : CondsOk env cs) {R : Sym}
    (h : nzIn cs R = true) : R.eval env ≠ 0 := by
  have hc' := mem_of_allOf hc (List.contains_iff_mem.mp h)
  simp only [SBool.eval, Sym.eval, cmp_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.and_self] at hc'
  intro h0
  rw [h0] at hc'
  simp at hc'

/-- A leaf of a walk is one of the leaves `walkL` checks. -/
theorem walkL_mem {A : Cut2} {jA : Option Nat} {es : List LeafL} {lv : List Leaf} (h : walkL A jA es lv = true)
    {lf : Leaf} (hlf : lf ∈ lv) : ∃ e, leafL A jA e lf = true := by
  simp only [walkL, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hlf
  have hi' : i < (es.zip lv).length := by simp [hlen, hi]
  have := hall _ (List.getElem_mem hi')
  rw [List.getElem_zip] at this
  exact ⟨_, this⟩

/-- A leaf `leafL` checks stops at a cut or a panic block, or calls `__rust_alloc` returning at the walk's cut's
return point. -/
theorem leafL_stop {A : Cut2} {jA : Option Nat} {e : LeafL} {lf : Leaf} (h : leafL A jA e lf = true) :
    (∃ d, lf.stop = .at d) ∨ ∃ B : Cut2, lf.stop = .call rustAllocLabel B.i ∧ A.ret = B.i := by
  cases e with
  | stop =>
    simp only [leafL, leafOk, Bool.and_eq_true] at h
    revert h
    cases lf.stop <;> simp
  | scan =>
    simp only [leafL, leafOk, Bool.and_eq_true, beq_iff_eq] at h
    exact .inl ⟨_, h.1.1.1.1.1⟩
  | go n =>
    simp only [leafL] at h
    rcases hn : levCuts[n]? with _ | ⟨B, oj⟩ <;> rw [hn] at h
    · simp at h
    · simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h
      exact .inl ⟨_, h.1.1.1.1.1.1.1⟩
  | alloc n =>
    simp only [leafL] at h
    rcases hn : levCuts[n]? with _ | ⟨B, _ | _⟩ <;> rcases jA with _ | j <;> rw [hn] at h <;> try (simp at h; done)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact .inr ⟨B, h.1.1.1.1.1.2, h.2⟩

/-- **The levels' cuts**: their regions and labels the frame's, their bounds `alignF`, no aliases, before 1584. -/
theorem levCut_facts : ∀ q ∈ levCuts, q.1.rs = rsF ∧ q.1.labels = labsF ∧ q.1.bounds = alignF ∧
    q.1.aliases = [] ∧ q.1.i < 1584 := by
  intro q hq
  simp only [levCuts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, by decide⟩

theorem walk_of {A : Cut2} {jA : Option Nat} {es : List LeafL} {lv : List Leaf}
    (hw : run code jumpTargets cutsC A.i A.S = some lv)
    (h : (run code jumpTargets cutsC A.i A.S).all (walkL A jA es) = true) :
    ∃ es lv, run code jumpTargets cutsC A.i A.S = some lv ∧ walkL A jA es lv = true :=
  ⟨es, lv, hw, by rw [hw] at h; exact h⟩

/-- **The levels' walks**, each checked by `walkL`. -/
theorem lev_walks : ∀ q ∈ levCuts,
    ∃ es lv, run code jumpTargets cutsC q.1.i q.1.S = some lv ∧ walkL q.1 q.2 es lv = true := by
  intro q hq
  simp only [levCuts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact walk_of w1195 w1195_ok
  · exact walk_of w1215 w1215_ok
  · exact walk_of w1216 w1216_ok
  · exact walk_of w1240 w1240_ok
  · exact walk_of w1241 w1241_ok
  · exact walk_of w1280 w1280_ok
  · exact walk_of w1281 w1281_ok
  · exact walk_of w1356 w1356_ok
  · exact walk_of w1357 w1357_ok
  · exact walk_of w1389 w1389_ok
  · exact walk_of w1390 w1390_ok
  · exact walk_of w1431 w1431_ok
  · exact walk_of w1432 w1432_ok
  · exact walk_of w1475 w1475_ok
  · exact walk_of w1476 w1476_ok
  · exact walk_of w1507 w1507_ok
  · exact walk_of w1508 w1508_ok
  · exact walk_of w1549 w1549_ok
  · exact walk_of w1550 w1550_ok

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

omit [Host] in
/-- A cut with the frame's regions and bounds: what `edge_step` and `alloc_stepB` ask of it. -/
theorem frame_cut {B : Cut2} (hrs : B.rs = rsF) :
    B.rs = rsF ++ [] ∧ B.rs.all (0 < ·.2) = true ∧ (List.range' 7 (B.rs.length - 7)).all B.born.contains = true ∧
      B.rs.length = 7 := by
  rw [hrs, rsF_eq]
  exact ⟨rfl, by decide, rfl, rfl⟩

/-- **A leaf of the levels' walks**, at a stop, the scan's head or a later cut of the levels. -/
theorem lev_leaf (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hM : BufInv M)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {A : Cut2} {jA : Option Nat}
    (hAm : (A, jA) ∈ levCuts) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A (QL M jA)) g st)
    {e : LeafL} {lf : Leaf} (hok : leafL A jA e lf = true) {st1 : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st1) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      (∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1584 (BaseB rt S σ0 m0 a c1584 (Q1584A M)) g' st') ∨
      ∃ B oj g', (B, oj) ∈ levCuts ∧ A.i < B.i ∧
        At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (BaseB rt S σ0 m0 a B (QL M oj)) g' st') st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hrsA, hlabA, -, -, -⟩ := levCut_facts _ hAm
  have hrsA' : A.rs = rsF ++ [] := by rw [hrsA, List.append_nil]
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hrsA, rsF_eq]; rfl
  cases e with
  | stop =>
    simp only [leafL, leafOk, Bool.and_eq_true] at hok
    obtain ⟨hst, hrsp⟩ := hok
    obtain ⟨d, hd⟩ : ∃ d, lf.stop = .at d := by revert hst; cases lf.stop <;> simp
    have hpc := hl.2.2
    rw [hd] at hst hpc
    exact (stop_leaf hp hA h0 hl.1 (by simpa using hrsp) (by simpa using hst) hpc).mono fun _ h => .inl h
  | scan =>
    simp only [leafL, Bool.and_eq_true] at hok
    obtain ⟨⟨hedge, hfr⟩, hkeys⟩ := hok
    obtain ⟨hrs, hpos, hborn, hlen⟩ := frame_cut (B := c1584) rfl
    refine .done _ (.inr (.inl ⟨_, edge_step h hS hA hrsA' hlabA hrs hpos hborn (bx := []) rfl hedge hl
      fun σ L hs' hreg hq => ?_⟩))
    obtain ⟨⟨p, ks, hm, hL, h82, h83, h02⟩, -⟩ := hq
    have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 (leafOk_edge_within hedge)
      (limOk_of (leafOk_edge_low hedge).1) hfr
    have hm' := hM.keep hk hm
    have hv : ∀ j s, (j, s) ∈ scanKeys →
        gOf (sigmaOf A c1584 lf.S) (A.envAt k g st.data) j = s.eval (A.envAt k g st.data) :=
      fun j s hj => gOf_key hkeys _ hj
    refine ⟨fun r b n h7 hb => (no_new hlen h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hlen h7 hb).elim,
      (fun _ hq => by cases hq), (fun _ hq => by cases hq), p, ks,
      ⟨hM.kr hm', hL, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, ?_, ?_, ?_, ?_, ?_, hm'⟩
    · rw [hv 32 (.var 1082) (by simp [scanKeys])]
      show g 1082 = _
      rw [h82]
      simp [off]
    · rw [hv 33 (.bin .add .W64 (.var 1082) (.bin .mul .W64 (.var 1002) (.lit 88))) (by simp [scanKeys])]
      show BinOp.apply .add .W64 (g 1082) (BinOp.apply .mul .W64 (g 1002) (BitVec.ofNat 64 88)) = _
      rw [add_eq, mul_eq, h82, h02, off, Nat.mul_comm 88, BitVec.ofNat_mul]
    · rw [hv 31 (.bin .mul .W64 (.var 1002) (.lit 88)) (by simp [scanKeys])]
      show BinOp.apply .mul .W64 (g 1002) (BitVec.ofNat 64 88) = _
      rw [mul_eq, h02, Nat.sub_zero, Nat.mul_comm 88, BitVec.ofNat_mul]
    · rw [hv 1082 (.var 1082) (by simp [scanKeys])]; exact h82
    · rw [hv 1083 (.var 1083) (by simp [scanKeys])]; exact h83
  | go n =>
    simp only [leafL] at hok
    rcases hn : levCuts[n]? with _ | ⟨B, oj⟩ <;> rw [hn] at hok
    · simp at hok
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨hedge, hfr⟩, hkeys⟩, hlt⟩, hnz⟩ := hok
      have hBm : (B, oj) ∈ levCuts := List.mem_of_getElem? hn
      obtain ⟨hrsB, -, hbdB, -, -⟩ := levCut_facts _ hBm
      obtain ⟨hrs, hpos, hborn, hlen⟩ := frame_cut hrsB
      refine .done _ (.inr (.inr ⟨B, oj, _, hBm, hlt, edge_step h hS hA hrsA' hlabA hrs hpos hborn (bx := [])
        (by rw [hbdB, List.append_nil]) hedge hl fun σ L hs' hreg hq => ?_⟩))
      have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 (leafOk_edge_within hedge)
        (limOk_of (leafOk_edge_low hedge).1) hfr
      refine ⟨fun r b n h7 hb => (no_new hlen h7 hb).elim,
        fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hlen h7 hb).elim, ?_, (fun _ hq => by cases hq),
        hq.1.keep hM (fun _ h => h) hk (vec_kept hkeys _), fun j hj => ?_⟩
      · obtain ⟨-, -, -, hal, -⟩ := levCut_facts _ hBm
        rw [hal]
        exact fun _ hq => by cases hq
      · rw [Option.mem_def] at hj
        subst hj
        exact ne_of_nzIn hl.2.1 hnz
  | alloc n =>
    simp only [leafL] at hok
    rcases hn : levCuts[n]? with _ | ⟨B, _ | _⟩ <;> rcases jA with _ | j <;> rw [hn] at hok <;> try (simp at hok; done)
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨hcall, hfr⟩, hstop⟩, hkeys⟩, hrdi⟩, hrsi⟩, hlt⟩, -⟩ := hok
      have hBm : (B, none) ∈ levCuts := List.mem_of_getElem? hn
      obtain ⟨hrsB, -, hbdB, hal, -⟩ := levCut_facts _ hBm
      obtain ⟨hrs, hpos, hborn, hlen⟩ := frame_cut hrsB
      obtain ⟨-, -, -, -, -, -, -, hnz0⟩ := hA.p
      have hj0 : g j ≠ 0 := hnz0 j rfl
      have hrdi' : reg st1.data .rdi = g j := hl.1.regs .rdi _ hrdi
      have hrsi' : (reg st1.data .rsi).toNat = 8 := by
        rw [show reg st1.data .rsi = _ from hl.1.regs .rsi _ hrsi]
        rfl
      have hpos' : 0 < (g j).toNat := by
        rcases Nat.eq_zero_or_pos (g j).toNat with h0 | h0
        · exact absurd (BitVec.eq_of_toNat_eq h0) hj0
        · exact h0
      refine (alloc_stepB h hSr hA hrsA' hlabA hcall hl hstop rfl rfl hrs hpos hborn (bx := [])
        (by rw [hbdB, List.append_nil])
        (Pc := fun σ m => RtPre rt Sr σ m ∧ 0 < (reg m .rdi).toNat ∧ PowTwo (reg m .rsi).toNat ∧ m.df = false)
        (Qc := fun σ m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
          (fun p ↦ p.toNat % (reg m .rsi).toNat = 0)) ∧ m'.df = false)
        hral (fun σ h1 h2 => ⟨h1, by rw [hrdi']; exact hpos', by rw [hrsi']; exact ⟨3, rfl⟩, h2⟩)
        (n := (g j).toNat) hpos' (al := fun p => p.toNat % 8 = 0)
        (fun σ d2 hq => by rw [hrdi', hrsi'] at hq; exact hq) ?_).mono
        fun _ h => .inr (.inr ⟨B, none, _, hBm, hlt, h⟩)
      intro st2 σ σ1 L hs1 hreg hq hs2 hkeep _
      have hk := blk_kept h hS hA hreg hs1.2.2.1 hl.1 (leafOk_call_within hcall)
        (limOk_of (leafOk_call_low hcall).1) hfr
      refine ⟨fun r b n h7 hb => (no_new hlen h7 hb).elim,
        fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hlen h7 hb).elim, ?_, (fun _ hq => by cases hq),
        hq.1.keep hM (fun _ h => List.mem_append_right _ h) (fun q hq => (hkeep q hq).trans (hk q hq))
          fun j hj => ?_, fun _ h => by cases h⟩
      · rw [hal]
        exact fun _ hq => by cases hq
      · have hres : [(Reg64.rax, 31)].find? (fun q => q.2 == j) = none := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl <;> rfl
        exact (gC_sv hres _ _).trans (vec_kept hkeys _ j hj)

/-- **From a cut of the levels to the scan's head**: a stop, or `c1584` with `Q1584A`. -/
theorem lev_run (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hM : BufInv M)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) :
    ∀ n {A : Cut2} {jA : Option Nat} {g : Nat → BitVec 64} {st : MachineState}, 1584 - A.i ≤ n →
      (A, jA) ∈ levCuts →
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A (QL M jA)) g st →
      Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
        At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1584 (BaseB rt S σ0 m0 a c1584 (Q1584A M)) g' st') st
  | n, A, jA, g, st, hn, hAm, hA => by
    obtain ⟨es, lv, hw, hwl⟩ := lev_walks _ hAm
    obtain ⟨-, -, -, -, hA84⟩ := levCut_facts _ hAm
    refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st1 hl => ?_)
    · obtain ⟨e, he⟩ := walkL_mem hwl hlf
      rcases leafL_stop he with ⟨d, hd⟩ | ⟨B, hst, hret⟩
      · rw [hd]; trivial
      · rw [hst]
        show (Host.addrOf (k + A.ret)).toBitVec = _
        rw [hret]
    · obtain ⟨e, he⟩ := walkL_mem hwl hlf
      refine (lev_leaf hp hral hM h hSr hAm hA he hl).bind fun st' h' => ?_
      rcases h' with h' | h' | ⟨B, oj, g', hBm, hlt, hB⟩
      · exact .done _ (.inl h')
      · exact .done _ (.inr h')
      · obtain ⟨-, -, -, -, hB84⟩ := levCut_facts _ hBm
        dsimp only at hA84 hB84
        match n with
        | 0 => omega
        | n + 1 => exact lev_run hp hral hM h hSr n (by omega) hBm hB

/-- **The levels** (1195 to 1584): from `c1195` with the blocks' `Vec`, a stop or the scan's head with
`Q1584A`. -/
theorem levels_run (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hM : BufInv M)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1195 (BaseB rt S σ0 m0 a c1195 (QL M none)) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1584 (BaseB rt S σ0 m0 a c1584 (Q1584A M)) g' st') st :=
  lev_run hp hral hM h hSr _ le_rfl (by simp [levCuts]) hA

end

end

end ProverAsm.Bus.X64.Balance.Steps
