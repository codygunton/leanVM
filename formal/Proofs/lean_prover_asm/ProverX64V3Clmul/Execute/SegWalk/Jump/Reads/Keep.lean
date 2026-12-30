module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Reads.Call
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Reads.Mid
public import ProverX64V3Clmul.Execute.SegWalk.ErrCall
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Glue
public import ProverX64V3Clmul.Execute.SegWalk.RunIn

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `reads`: the frame across the piece

The piece writes, in its frame, only its cuts' dirty ranges (`RowKit.kitDirty ++ D`), all of them
`fw`'s (`cover_D`, checked over every frame offset). So at a cut:

- `keep_off`, `keep_word`: a frame byte, a frame word off the dirty ranges is as at the piece's
  entry;
- `keep_fw`: a frame byte outside `fw` is as at the piece's entry;
- `Mid.of_seg`: `Mid` at a cut's machine on its segment (`RowKit.RC.Seg`);
- `leaf_segF`: a leaf writing only the frame below the rows' area keeps the machine on its
  segment;
- `tag_eval`, `load_word`: a read's result's tag test and word, from `ReadOut`;
- `dirty_fw`: the error call's dirty bytes (`ErrCall.DirtyN`) are `fw`'s.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC rs0 kitDirty limOk)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (sub8_add)
open ProverAsm.Model.Execute (inK)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- `fw`'s frame ranges (offsets from `R`). -/
def fwL : List (Nat × Nat) :=
  [(24, 8), (32, 8), (48, 8), (64, 8), (96, 8), (112, 8), (124, 4), (144, 4), (160, 8),
    (192, errBytes), (528, 32), (rowsOff 4, 32), (2456, 3 * faultBytes)]

/-- Region 0's offset `j` (`R - 8 + j`) is `fw`'s: the return slot or one of `fwL`. -/
def fwOff (j : Nat) : Bool := decide (j < 8) || fwL.any fun q ↦ decide (q.1 + 8 ≤ j ∧ j < q.1 + 8 + q.2)

/-- A dirty range `q` misses region 0's offset `j`, and a range of the segment or the GOT slot
lies inside it. -/
def offOk (j : Nat) (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (j < q.2.1 ∨ q.2.2 ≤ j)) || (q.1 == 1 && decide (q.2.2 ≤ 272)) ||
    (q.1 == 2 && decide (q.2.2 ≤ 8))


/-- **Every frame offset is off the piece's dirty ranges or `fw`'s.** -/
theorem cover_D : ∀ j < 2808, (kitDirty ++ Reads.D).all (offOk j) = true ∨ fwOff j = true := by
  -- by blocks of 256 offsets: one `decide` over all 2808 recurses too deep in the kernel
  have h : ∀ i < 11, ∀ j < 256,
      (kitDirty ++ Reads.D).all (offOk (256 * i + j)) = true ∨ fwOff (256 * i + j) = true := by
    decide +kernel
  intro j _
  have := h (j / 256) (by omega) (j % 256) (Nat.mod_lt _ (by decide))
  rwa [Nat.div_add_mod] at this

/-- **A read's call's side conditions** from `A` to `B` (`read_call`'s): the walk's writes `lim`
in the frame below the rows' area, the ranges from region `3` on born, `σ` off the kit's ghosts. -/
structure CallKit (A B : Cut2) (σ : List (Nat × Sym)) (lim : List (Nat × Nat × Nat)) (o : Nat) :
    Prop where
  l : limOk lim = true
  l0 : lim.all (fun q ↦ q.1 == 0) = true
  hi : lim.filter (3 ≤ ·.1) = []
  born : RowKit.highBorn A (A.dirty ++ lim ++ Reads.climK o) = true
  gh : RowKit.ghKeys.all (fun j ↦ σ.lookup j == none &&
    !(([] : List (Reg64 × Nat)).map (·.2)).contains j) = true
  rs : B.rs.length ≤ 3
  bd : B.bounds = []
  al : B.aliases = []

theorem kit_E : CallKit Reads.E Reads.R1 [] Reads.limR 2456 := by
  constructor <;> decide +kernel
theorem kit_R1 : CallKit Reads.R1 Reads.R2 Reads.σc Reads.limC 2528 := by
  constructor <;> decide +kernel
theorem kit_R2 : CallKit Reads.R2 Reads.R3 Reads.σd Reads.limD 2600 := by
  constructor <;> decide +kernel

/-- The fault's and the row's edges: their ranges from region `3` on born, their writes in the
frame below the rows' area, their ghosts off the kit's. -/
theorem born_F : RowKit.highBorn Reads.R1 (Reads.R1.dirty ++ []) = true ∧
    RowKit.highBorn Reads.R2 (Reads.R2.dirty ++ []) = true ∧
    RowKit.highBorn Reads.R3 (Reads.R3.dirty ++ []) = true ∧
    RowKit.highBorn Reads.R3 (Reads.R3.dirty ++ Reads.limF) = true ∧
    RowKit.ghKeys.all (fun j ↦ Reads.σf.lookup j == none) = true ∧ limOk Reads.limF = true ∧
    Reads.limF.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 1160)) = true := by
  decide +kernel

/-- `X`'s words `c`, `d`, `f`, and its regions. -/
theorem X_words : (⟨0, 32, 8, .var 43⟩ : Write) ∈ Reads.X.words ∧
    (⟨0, 168, 8, .var 44⟩ : Write) ∈ Reads.X.words ∧ (⟨0, 40, 8, .var 45⟩ : Write) ∈ Reads.X.words ∧
    Reads.X.rs.length ≤ 3 := by
  decide +kernel

/-- `X`'s words, the reads' counts. -/
theorem X_cnts : (⟨0, 72, 4, .var 46⟩ : Write) ∈ Reads.X.words ∧
    (⟨0, 120, 4, .var 47⟩ : Write) ∈ Reads.X.words ∧
    (⟨0, 152, 4, .var 48⟩ : Write) ∈ Reads.X.words := by
  decide +kernel

theorem fwL_ok : fwL.all (fun q ↦ decide (0 < q.2 ∧ q.1 + q.2 ≤ 2800)) = true := by decide

end

public section

variable [Host] {k : Nat} {c : OpCtx}

/-- **A frame byte at an offset of `fw`** is `fw`'s. -/
theorem fw_of_num (H : OpPre c) {p : BitVec 64} (hp1 : c.R.toNat - 8 ≤ p.toNat) (h : fwOff (p.toNat + 8 - c.R.toNat) = true) : fw c p := by
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  unfold fwOff at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · left
    have hnw : NoWrap (c.R - 8#64) 8 := by
      have := H.frame.noWrap
      unfold NoWrap at this ⊢
      unfold frameReg frameRegBytes at this
      dsimp only at this
      omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw,
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]
    simp only [decide_eq_true_eq] at h
    omega
  · obtain ⟨q, hq, hq'⟩ := List.any_eq_true.1 h
    simp only [decide_eq_true_eq] at hq'
    have hok := List.all_eq_true.1 fwL_ok q hq
    simp only [decide_eq_true_eq] at hok
    refine .inr ⟨q, hq, ?_⟩
    obtain ⟨hnw, he, -⟩ := Arith.frame_range H.toHFrame hok.1 hok.2
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, he]
    omega

/-- **The error call's dirty bytes are `fw`'s**: the return slot, `48`, `112`, the error, the
fault's `fb ≤ 32` bytes at `528`. -/
theorem dirty_fw (H : OpPre c) {fb : Nat} (hfb : fb ≤ 32) {p : BitVec 64}
    (hp : ErrCall.DirtyN fb c.R p) : fw c p := by
  obtain ⟨q, hq, h1, h2⟩ := hp
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  simp only [ErrCall.dirtyE, List.mem_cons, List.not_mem_nil, or_false] at hq
  refine fw_of_num H (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 <;> omega) ?_
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 <;>
    simp only [fwOff, fwL, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      decide_eq_true_eq, errBytes, faultBytes, show rowsOff 4 = 1280 from rfl] <;> omega

variable {r : RC}

/-- **A frame byte off a cut's dirty ranges** (region 0's offset `j`) is as at the piece's
entry. -/
theorem keep_off (P : r.Pre) {B : Cut2} (hrs : B.rs = rs0 ++ [])
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k B Q g st) {p : BitVec 64} {j : Nat} (hj : j < 2808)
    (hpj : p.toNat = r.c.R.toNat - 8 + j) (hoff : B.dirty.all (offOk j) = true) :
    st.data.dmem.get? p = r.m.dmem.get? p := by
  obtain ⟨h8, e8, htop⟩ := RowKit.RC.frame_nums P.toLoc
  have hpe : p = r.c.R - 8#64 + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    rw [hpj, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by rw [e8]; omega), e8]
  refine hA.frame p fun h ↦ ?_
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | (h | h) | h | h
  · rw [RowKit.RC.regions_gh (k := k) hrs hA.p.1] at hb
    have hq' := List.all_eq_true.1 hoff q hq
    simp only [offOk, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq'
    obtain ⟨n0, hn0⟩ : ∃ n0, q.1 = n0 := ⟨_, rfl⟩
    rw [hn0] at hb hq'
    have hlt : n0 < 3 := (List.getElem?_eq_some_iff.mp hb).1
    interval_cases n0 <;>
      simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    · rw [e8] at h1 h2
      omega
    · have hap : Apart (r.c.R - 8#64) 2808 r.c.sa 272 := P.fr.seg _ List.mem_cons_self
      unfold Apart at hap
      rw [e8] at hap
      omega
    · have hap := (RowKit.RC.got_facts P.toLoc).2.2.1
      unfold Apart at hap
      rw [e8] at hap
      omega
  all_goals first
    | exact RowKit.RC.out_frame P j hj (hpe ▸ h)
    | exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (by
        have hm := P.fr.mapped j hj
        rwa [show (frameReg r.c.R).1 = r.c.R - 8#64 from rfl, ← hpe] at hm) h

/-- **A frame word off a cut's dirty ranges** is as at the piece's entry. -/
theorem keep_word (P : r.Pre) {B : Cut2} (hrs : B.rs = rs0 ++ [])
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k B Q g st) {o n v : Nat} (hon : o + n ≤ 2800)
    (hoff : (List.range n).all (fun i ↦ B.dirty.all (offOk (o + 8 + i))) = true)
    (hw : WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 o) n v) :
    WordAt st.data.dmem (r.c.R + BitVec.ofNat 64 o) n v := by
  obtain ⟨h8, e8, htop⟩ := RowKit.RC.frame_nums P.toLoc
  refine hw.of_agree fun i hi ↦ keep_off P hrs hA (j := o + 8 + i) (by omega) ?_
    (List.all_eq_true.1 hoff i (List.mem_range.2 hi))
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show r.c.R.toNat + o < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show r.c.R.toNat + o + i < 2 ^ 64 by omega)]
  omega

/-- **A frame byte outside `fw`** at a cut of the piece is as at the piece's entry. -/
theorem keep_fw (H : OpPre c) (P : r.Pre) (hc : r.c = c) {B : Cut2} (hrs : B.rs = rs0 ++ [])
    (hd : B.dirty = kitDirty ++ Reads.D ++ [])
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k B Q g st) {p : BitVec 64}
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) (hfw : ¬ fw c p) :
    st.data.dmem.get? p = r.m.dmem.get? p := by
  subst hc
  obtain ⟨h8, e8, htop⟩ := RowKit.RC.frame_nums P.toLoc
  have hnw : NoWrap (r.c.R - 8#64) 2808 := P.fr.noWrap
  have hpn := (ProverX64V3Clmul.Runtime.inRange_iff hnw).1 hp
  rw [e8] at hpn
  rcases cover_D (p.toNat + 8 - r.c.R.toNat) (by omega) with h | h
  · exact keep_off P hrs hA (j := p.toNat + 8 - r.c.R.toNat) (by omega) (by omega)
      (by rw [hd, List.append_nil]; exact h)
  · exact absurd (fw_of_num H (by omega) h) hfw

omit [Host] in
/-- `low l`'s entries are `l`'s. -/
theorem all_low {l : List (Nat × Nat × Nat)} {f : Nat × Nat × Nat → Bool} (h : l.all f = true) :
    (RowKit.low l).all f = true :=
  List.all_eq_true.2 fun q hq ↦ List.all_eq_true.1 h q (List.mem_filter.1 hq).1

variable {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr}

/-- **A leaf writing only the frame below the rows' area** keeps the machine on its segment. -/
theorem leaf_segF (P : r.Pre) {A B : Cut2} (hrs : A.rs = rs0 ++ [])
    (hrsp : A.S.reg .rsp = some (.ptr 0 8)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st)
    (hS : r.Seg σc hc sc tbc st.data) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') {σ : List (Nat × Sym)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p S lim = true) (hl : limOk lim = true)
    (hl0 : lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 1160)) = true) :
    r.Seg σc hc sc tbc d' := by
  obtain ⟨hg, -, -⟩ := hA.p
  obtain ⟨h0, -⟩ := RowKit.RC.env_gh (k := k) hrs hg (d := st.data)
  obtain ⟨hk, hso⟩ := RowKit.RC.leaf_same hA hm hok
  refine RowKit.RC.leaf_seg P hrs hrsp hA hS hm hok hl (fun a ⟨q, hq, _⟩ ↦ ?_) rfl rfl
    (hS.step.held.agree hk fun a ha ↦ hso a fun hq ↦ ?_)
  · have := (List.all_eq_true.1 hl0 q (List.mem_filter.1 hq).1)
    have h3 := (List.mem_filter.1 hq).2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this h3
    omega
  · obtain ⟨q, hq, b, sz, hb, hlo, hhi'⟩ := hq
    have hq' := List.all_eq_true.1 hl0 q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
    rw [hq'.1, h0] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨h8, e8, htop⟩ := RowKit.RC.frame_nums P.toLoc
    refine foot_not_frame hS.step.held (RowKit.RC.Seg.frameOk P hS).1 ha ?_
    show InRange (r.c.R - 8#64) 2808 a
    rw [ProverX64V3Clmul.Runtime.inRange_iff (show (r.c.R - 8#64).toNat + 2808 ≤ 2 ^ 64 by
      rw [e8]; omega), e8]
    rw [e8] at hlo hhi'
    omega

/-- **A word of region 0 loaded** (`R - 8` its base): the word at `R + o`. -/
theorem load_word {env : Env} {R : BitVec 64} (hb : env.base 0 = R - 8#64) {o n v : Nat}
    (hn : n ≤ 8) (h : WordAt env.mem0 (R + BitVec.ofNat 64 o) n v) :
    (Sym.load 0 (o + 8) n).eval env = BitVec.ofNat 64 v := by
  have hl := wordAt_load (r := 0) (o := o + 8) (n := n) hb
    (by rw [sub8_add _ _ (by omega), Nat.add_sub_cancel]; exact h.1) hn
  rw [sub8_add _ _ (by omega), Nat.add_sub_cancel] at hl
  have e : ((env.load 0 (o + 8) n).toNat) = v := hl.2.symm.trans h.2
  show env.load 0 (o + 8) n = _
  apply BitVec.eq_of_toNat_eq
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact lt_of_lt_of_le (FrameAddress.wordAt_lt h)
    (by calc 256 ^ n ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hn
      _ = 2 ^ 64 := by norm_num)

/-- **A read's tag test** (`cmpl $-1, o(%rsp)`; `jne` to the fault): taken iff the read's word is
not in `K`. -/
theorem tag_eval {env : Env} {R : BitVec 64} (hb : env.base 0 = R - 8#64) {o : Nat}
    {x : LeanVM.Parameters.E × Nat × SegMem GPow} {d : MachineData} (hd : env.mem0 = d.dmem)
    (hr : Reads.ReadOut x (R + BitVec.ofNat 64 o) d) :
    (Reads.tagC o).eval env =
      (match inK x.1 with | .ok _ => false | .error _ => true) := by
  unfold Reads.ReadOut at hr
  have key : ∀ t, WordAt d.dmem (R + BitVec.ofNat 64 o) 4 t →
      (Reads.tagC o).eval env =
        !(CmpOp.apply .eq .W32 (BitVec.ofNat 64 t) (BitVec.ofNat 64 18446744073709551615)) := by
    intro t ht
    rw [show (Reads.tagC o).eval env = !(CmpOp.apply .eq .W32 ((Sym.load 0 (o + 8) 4).eval env)
      ((Sym.lit 18446744073709551615).eval env)) from rfl, load_word hb (by decide) (hd ▸ ht)]
    rfl
  split at hr
  · rename_i v hv
    rw [hv, key _ hr.1]
    show (!(CmpOp.apply .eq .W32 (BitVec.ofNat 64 (2 ^ 32 - 1)) 18446744073709551615#64)) = false
    decide
  · rename_i e he
    rw [he, key _ hr]
    show (!(CmpOp.apply .eq .W32 (BitVec.ofNat 64 2) 18446744073709551615#64)) = true
    decide

variable {s : SegMem GPow} {m : MachineData}

/-- **`Mid` at a cut's machine**: on its segment as `sc` (a step from `Mid`'s machine, the rows'
counts kept), RSP `R`, the direction flag clear, R15 kept, the frame outside `fw` kept, and
`Mid`'s words. -/
theorem Mid.of_seg (H : OpPre c) (M : Mid c s m) {d : MachineData}
    (hS : M.rc.Seg σc hc sc tbc d) (hrows : sc.seg.rows = s.seg.rows)
    (hrsp : rspOf d = c.R) (hdf : d.df = false) (hr15 : reg d .r15 = reg m .r15)
    (hkeep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      d.dmem.get? p = m.dmem.get? p)
    (hsegW : WordAt d.dmem c.R 8 c.sa.toNat)
    (hpendW : WordAt d.dmem (c.R + 176#64) 8 (c.sa + 48#64).toNat)
    (hfixW : WordAt d.dmem (c.R + 488#64) 8 (c.sa + 24#64).toNat)
    (hprogW : WordAt d.dmem (c.R + 88#64) 8 c.prog)
    (hcacheW : WordAt d.dmem (c.R + 496#64) 8 (c.sa + 192#64).toNat)
    (hfpW : WordAt d.dmem (c.R + 124#64) 4 c.fp) : Mid c sc d := by
  have P := Mid.pre H M
  have hrm : rspOf m = c.R := M.rsp
  have hst : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σc hc sc tbc c.m0 d := by
    refine (SegStep.trans M.entry.2.1 M.entry.2.2 P.step hS.step M.own fun p h1 h2 ↦ ?_).mono
      fun p hp ↦ ?_
    · refine absurd ?_ h2
      show scratchRet m (c.S + 8) p
      unfold scratchRet at h1 ⊢
      rw [hrm, ← M.entry.1]
      exact h1
    · rcases hp with hp | hp
      · exact hp
      · rcases hp with hp | ⟨hp, -⟩
        · left
          unfold scratchRet at hp ⊢
          rw [show rspOf M.rc.m = c.R from hrm, ← M.entry.1] at hp
          exact hp
        · exact .inr hp
  obtain ⟨hra, hro⟩ := RowKit.RC.Seg.rows P hS hrows
  obtain ⟨hF, hlk⟩ := RowKit.RC.Seg.frameOk P hS
  exact {
    rsp := hrsp
    df := hdf
    keep := fun p hp hfw ↦ (hkeep p hp hfw).trans (M.keep p hp hfw)
    r15 := hr15.trans M.r15
    step := ⟨σc, hc, tbc, hst, hra, RowKit.RC.Seg.on P hS hrsp hdf, hF, hlk, hro⟩
    entry := M.entry
    own := hS.own.trans M.own
    align := M.align
    segW := hsegW
    pendW := hpendW
    fixW := hfixW
    progW := hprogW
    cacheW := hcacheW
    fpW := hfpW }

/-- **`Mid` at a cut of the piece**, its machine on its segment as `sc`, the rows' counts kept:
`Mid`'s words off the cut's dirty ranges. -/
theorem mid_at (H : OpPre c) (M : Mid c s m) {B : Cut2} (hrs : B.rs = rs0 ++ [])
    (hd : B.dirty = kitDirty ++ Reads.D ++ []) (hrsp : B.S.reg .rsp = some (.ptr 0 8))
    (hr15 : B.S.reg .r15 = some (.var 15)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : M.rc.At k B Q g st)
    (hS : M.rc.Seg σc hc sc tbc st.data) (hrows : sc.seg.rows = s.seg.rows) :
    Mid c sc st.data := by
  have P := Mid.pre H M
  have hseg : WordAt st.data.dmem c.R 8 c.sa.toNat := by
    have h := keep_word P hrs hA (o := 0) (n := 8) (v := c.sa.toNat) (by decide)
      (by rw [hd]; decide) (by rw [BitVec.add_zero]; exact M.segW)
    rwa [BitVec.add_zero] at h
  exact Mid.of_seg H M hS hrows (RowKit.RC.rsp_at hrs hrsp hA) hA.p.2.1
    ((hA.m.regs .r15 _ hr15).trans (hA.fixed.regs .r15))
    (fun p hp hfw ↦ keep_fw H P rfl hrs hd hA hp hfw) hseg
    (keep_word P hrs hA (o := 176) (by decide) (by rw [hd]; decide) M.pendW)
    (keep_word P hrs hA (o := 488) (by decide) (by rw [hd]; decide) M.fixW)
    (keep_word P hrs hA (o := 88) (by decide) (by rw [hd]; decide) M.progW)
    (keep_word P hrs hA (o := 496) (by decide) (by rw [hd]; decide) M.cacheW)
    (keep_word P hrs hA (o := 124) (by decide) (by rw [hd]; decide) M.fpW)

end

end ProverX64V3Clmul.Execute.SegWalk.Jump
