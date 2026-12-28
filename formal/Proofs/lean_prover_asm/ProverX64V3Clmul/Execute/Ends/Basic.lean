module

public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.LoopEnv
public import ProverX64V3Clmul.Execute.SegRun.WordMove
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Step
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.Pool.Basic

/-!
# A walk's ends: leaves by their shape, words written, blocks given back (x86-64)

What the ends of `walk::<Mem>` and `walk::<Segment>` (the write-back, the error exit) share, with no
walk in it:

- `LSpec`, `meets`, `walk_meets`: a walk's leaves checked against shapes (the conditions, the stop,
  the writes, some registers), and run by their shape;
- `writesWords`, `Match.word_written`: the words a walk wrote;
- `wordAt_moveOff`, `vecHdrAt_move`: words that moved with their bytes (`WordAt.move`);
- `mem_eraseAll_iff`: the live blocks after blocks were given back;
- `frame_extend`, `errAt_of_agree`, `wordAt_retOf`.
-/

namespace ProverX64V3Clmul.Execute.Ends

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.KeccakGkr (Frame eraseAll)

open ProverX64V3Clmul.Execute.SegRun (walkResBytes ErrAt)

@[expose] public section

/-! ## Leaves by their shape -/

/-- **What a proof reads of a leaf**: its conditions, its stop, its writes and some registers. -/
structure LSpec where
  conds : List (SBool × Bool)
  stop : Stop
  mem : List Write
  regs : List (Reg64 × Sym)

/-- The leaf has the shape. -/
def LeafIs (lf : Leaf) (sp : LSpec) : Prop :=
  lf.conds = sp.conds ∧ lf.stop = sp.stop ∧ lf.S.mem = sp.mem ∧ ∀ rv ∈ sp.regs, lf.S.reg rv.1 = some rv.2

/-- The leaves have the shapes, in order (a check the kernel runs on a walk's literal leaves). -/
def meets : List Leaf → List LSpec → Bool
  | [], [] => true
  | lf :: lv, sp :: sps =>
    decide (lf.conds = sp.conds) && decide (lf.stop = sp.stop) && decide (lf.S.mem = sp.mem) &&
      sp.regs.all (fun rv ↦ decide (lf.S.reg rv.1 = some rv.2)) && meets lv sps
  | _, _ => false

/-- A call's return address: the shapes' calls return to `i`. -/
def callsTo (i : Nat) (sps : List LSpec) : Bool :=
  sps.all fun sp ↦ match sp.stop with
    | .call _ j | .callAt _ j => j == i
    | _ => true

/-- `x = 0`, as `cmp $0, x` tests it. -/
def cZ (x : Sym) : SBool := .cmp .eq .W64 x (.lit 0)

/-- `x = 0`, as `test x, x` tests it. -/
def cT (x : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)

/-- **A walk wrote the words `ws`** (region, offset, bytes, value). -/
def writesWords (mem : List Write) (ws : List (Nat × Nat × Nat × Sym)) : Bool :=
  ws.all fun q ↦ (List.range q.2.2.1).all fun i ↦ findWrite q.1 (q.2.1 + i) mem == some (q.2.2.2, i)

end

public section

/-- **A leaf of leaves of the shapes** has one of them. -/
theorem meets_mem : ∀ {lv : List Leaf} {sps : List LSpec}, meets lv sps = true → ∀ lf ∈ lv,
    ∃ sp ∈ sps, LeafIs lf sp
  | [], _, _, _, h => absurd h List.not_mem_nil
  | _ :: _, [], h, _, _ => by simp [meets] at h
  | lf :: lv, sp :: sps, h, x, hx => by
    simp only [meets, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨sp, List.mem_cons_self, h1, h2, h3, h4⟩
    · obtain ⟨sp', hsp, hl⟩ := meets_mem h5 x hx
      exact ⟨sp', List.mem_cons_of_mem _ hsp, hl⟩

/-- **The walk's calls return where the environment says**. -/
theorem retOk_of_meets [Host] {env : Env} {k i : Nat} (hret : env.ret = (Host.addrOf (k + i)).toBitVec)
    {lv : List Leaf} {sps : List LSpec} (hm : meets lv sps = true) (hc : callsTo i sps = true) :
    ∀ lf ∈ lv, lf.stop.RetOk env k := by
  intro lf hlf
  obtain ⟨sp, hsp, -, hst, -⟩ := meets_mem hm lf hlf
  have := List.all_eq_true.mp hc sp hsp
  rw [hst]
  cases h : sp.stop <;> simp_all [Stop.RetOk]

/-- **A walk whose leaves have the shapes `sps`**, its calls returning to `r`, run from a machine
state: `cont` from each leaf by its shape. -/
theorem walk_meets [Host] {code : List Directive} {jt : List (Nat × Nat)} {k : Nat}
    (hpl : Placed code k) {cuts : List Nat} {i r : Nat} {S : SState} {sps : List LSpec}
    (hw : ∃ lv, run code jt cuts i S = some lv ∧ meets lv sps = true) {env : Env}
    (hwf : env.WFRo) (hret : env.ret = (Host.addrOf (k + r)).toBitVec) (hc : callsTo r sps = true)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop}
    (cont : ∀ sp ∈ sps, ∀ (lf : Leaf) st', LeafIs lf sp → lf.Holds env k st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨lv, hrun, hmt⟩ := hw
  exact walk_cases hpl hrun hwf (retOk_of_meets hret hmt hc) hpc hm fun lf hlf st' h ↦
    let ⟨sp, hsp, his⟩ := meets_mem hmt lf hlf
    cont sp hsp lf st' his h

/-- A leaf's conditions, from its shape's. -/
theorem LeafIs.conds [Kraken.Labels] {env : Env} {lf : Leaf} {sp : LSpec} (h : LeafIs lf sp)
    (hc : CondsOk env lf.conds) : CondsOk env sp.conds := by
  unfold LeafIs at h; rw [← h.1]; exact hc

/-- A leaf's register, from its shape's. -/
theorem LeafIs.reg [Kraken.Labels] {env : Env} {lf : Leaf} {sp : LSpec} (h : LeafIs lf sp)
    {m : MachineData} (hm : Match env lf.S m) {r : Reg64} {v : Sym} (hr : (r, v) ∈ sp.regs) :
    reg m r = v.eval env := by
  unfold LeafIs at h
  exact hm.regs r v (h.2.2.2 (r, v) hr)

/-- A leaf at a directive. -/
theorem leaf_pc [Host] {env : Env} {k : Nat} {lf : Leaf} {sp : LSpec} (his : LeafIs lf sp) {i : Nat}
    (hs : sp.stop = .at i) {st : MachineState} (h : lf.stop.Ok env k st) :
    st.pc = Host.addrOf (k + i) := by
  have e := his.2.1
  rw [e, hs] at h
  exact h

/-- A shape's single condition. -/
theorem cond1 [Kraken.Labels] {env : Env} {lf : Leaf} {sp : LSpec} (his : LeafIs lf sp)
    (hc : CondsOk env lf.conds) {b : SBool} {v : Bool} (hsp : sp.conds = [(b, v)]) : b.eval env = v := by
  have := his.conds hc
  rw [hsp] at this
  exact this.1

theorem cZ_eval [Kraken.Labels] (env : Env) (x : Sym) : (cZ x).eval env = decide (x.eval env = 0) := by
  simp only [cZ, SBool.eval, CmpOp.apply, Sym.eval, low_W64]
  exact beq_eq_decide _ _

theorem cT_eval [Kraken.Labels] (env : Env) (x : Sym) : (cT x).eval env = decide (x.eval env = 0) := by
  simp only [cT, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  exact beq_eq_decide _ _

/-- `ofNat v = 0` for `v < 2 ^ 64` is `v = 0`. -/
theorem ofNat_eq_zero {v : Nat} (hv : v < 2 ^ 64) : BitVec.ofNat 64 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
  · rintro rfl; rfl

/-! ## Write ranges -/

section

variable [Kraken.Labels] {m : MachineData} {fixed : List Region} {ro : List Nat} {ret : BitVec 64}

end

/-! ## Words -/

/-- A word below `2 ^ 64`'s `ofNat` is `0` iff it is. -/
theorem wordAt_ofNat_zero {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    BitVec.ofNat 64 v = 0 ↔ v = 0 :=
  ofNat_eq_zero (by have := LoopEnv.lt_of_wordAt h; simpa using this)

/-- The bytes of `x`'s low `n` bytes are the word `x mod 256 ^ n`. -/
theorem wordAt_written {d : DataMem} {a x : BitVec 64} {n : Nat}
    (h : BytesAt d a ((List.range n).map (Sym.byteOf x))) : WordAt d a n (x.toNat % 256 ^ n) := by
  refine wordAt_of_digits (Nat.mod_lt _ (by positivity)) fun i hi ↦ ?_
  have := h i (by simpa using hi)
  rw [this, List.getElem_map, List.getElem_range, ProverX64V3Clmul.Hints.byteOf_eq']
  have hpow : 256 ^ n = 256 ^ i * 256 ^ (n - i) := by rw [← pow_add]; congr 1; omega
  have key : x.toNat % 256 ^ n / 256 ^ i % 256 = x.toNat / 256 ^ i % 256 := by
    rw [hpow, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_pow_self 256 (by omega : n - i ≠ 0))]
  congr 1
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  exact key.symm

/-- The writes `ws` (region, offset, bytes, value) are in the walk's state. -/
theorem writesWords_spec {mem : List Write} {ws : List (Nat × Nat × Nat × Sym)}
    (h : writesWords mem ws = true) {q : Nat × Nat × Nat × Sym} (hq : q ∈ ws) :
    ∀ i < q.2.2.1, findWrite q.1 (q.2.1 + i) mem = some (q.2.2.2, i) := by
  intro i hi
  have := List.all_eq_true.mp (List.all_eq_true.mp h q hq) i (List.mem_range.mpr hi)
  simpa using this

/-- **A word a walk wrote**, `n ≤ size` bytes of `v` at offset `o` of region `r`. -/
theorem Match.word_written [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData}
    (hm : Match env S m') {ws : List (Nat × Nat × Nat × Sym)} (hws : writesWords S.mem ws = true)
    {r o n : Nat} {v : Sym} (hq : (r, o, n, v) ∈ ws) {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) :
    WordAt m'.dmem (b + BitVec.ofNat 64 o) n ((v.eval env).toNat % 256 ^ n) :=
  wordAt_written (hm.bytesAt_write hb hle (writesWords_spec hws hq))

/-- **Two ranges that share no byte are apart**, neither wrapping. -/
theorem apart_of_forall {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k)
    (hn : 0 < n) (hk : 0 < k) (h : ∀ j < n, ¬ InRange b k (a + BitVec.ofNat 64 j)) : Apart a n b k := by
  unfold Apart
  unfold NoWrap at ha hb
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  by_cases hab : a.toNat ≤ b.toNat
  · have hj := h (b.toNat - a.toNat) (by omega)
    apply hj
    rw [ProverX64V3Clmul.Runtime.inRange_iff hb, KeccakGkr.toNat_add_of_lt (by omega)]
    omega
  · have hj := h 0 (by omega)
    apply hj
    rw [ProverX64V3Clmul.Runtime.inRange_iff hb, KeccakGkr.toNat_add_of_lt (by omega)]
    omega

/-! ## Blocks given back -/

/-- Giving back blocks leaves a sublist. -/
theorem eraseAll_sublist : ∀ (ds l : List Region), List.Sublist (eraseAll ds l) l
  | [], _ => List.Sublist.refl _
  | x :: ds, l => (eraseAll_sublist ds (l.erase x)).trans List.erase_sublist

/-- After giving back `ds` in turn, a block of `ds` is no longer live, if it was live at most once. -/
theorem not_mem_eraseAll {b : Region} : ∀ {ds l : List Region}, l.count b ≤ 1 → b ∈ ds →
    b ∉ eraseAll ds l
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: ds, l, hc, h => by
    change b ∉ eraseAll ds (l.erase x)
    have hc' : (l.erase x).count b ≤ 1 :=
      le_trans ((List.erase_sublist (l := l) (a := x)).count_le b) hc
    by_cases hx : b = x
    · subst hx
      have h0 : (l.erase b).count b = 0 := by
        rw [List.count_erase_self]; omega
      intro hm
      have := (eraseAll_sublist ds (l.erase b)).count_le b
      have h1 := List.count_pos_iff.mpr hm
      omega
    · exact not_mem_eraseAll hc' ((List.mem_cons.mp h).resolve_left hx)

/-- A block of positive size in a list pairwise apart is there at most once. -/
theorem count_le_one {l : List Region} (hl : l.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) {b : Region}
    (hb : 0 < b.2) : l.count b ≤ 1 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hy : y = b
    · subst hy
      have h0 : l.count y = 0 := List.count_eq_zero.mpr fun hm ↦ by
        have := hl.1 y hm; unfold Apart at this; omega
      simp [h0]
    · simpa [List.count_cons, hy] using ih hl.2

/-- **The live blocks after giving back `ds`**: the others. -/
theorem mem_eraseAll_iff {l ds : List Region} (hl : l.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2)
    (hpos : ∀ x ∈ ds, 0 < x.2) {b : Region} : b ∈ eraseAll ds l ↔ b ∈ l ∧ b ∉ ds := by
  constructor
  · intro h
    exact ⟨(eraseAll_sublist ds l).subset h,
      fun hb ↦ not_mem_eraseAll (count_le_one hl (hpos b hb)) hb h⟩
  · exact fun ⟨h1, h2⟩ ↦ ProverX64V3Clmul.KeccakGkr.mem_eraseAll h1 h2

/-- Blocks pairwise apart and of positive size are distinct. -/
theorem nodup_of_apart {l : List Region} (hl : l.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2)
    (hpos : ∀ x ∈ l, 0 < x.2) : l.Nodup := by
  have hpw' : l.Pairwise fun x y ↦ (0 < x.2 ∧ Apart x.1 x.2 y.1 y.2) :=
    List.Pairwise.imp_of_mem (fun hx _ hap ↦ ⟨hpos _ hx, hap⟩) hl
  refine hpw'.imp fun ⟨hp, hap⟩ e ↦ ?_
  subst e
  unfold Apart at hap
  omega

/-- In a list without repeats, a block after a prefix is not in it. -/
theorem not_mem_of_prefix {F d e : List Region} (hF : F.Nodup) (h : d ++ e <+: F) {x : Region}
    (hx : x ∈ e) : x ∉ d := by
  obtain ⟨t, rfl⟩ := h
  have hn : (d ++ e).Nodup := hF.sublist (List.sublist_append_left _ _)
  exact fun hd ↦ List.disjoint_of_nodup_append hn hd hx

end

end ProverX64V3Clmul.Execute.Ends
