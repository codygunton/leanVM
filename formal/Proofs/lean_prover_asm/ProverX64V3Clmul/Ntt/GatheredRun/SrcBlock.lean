module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcHead
public import ProverX64V3Clmul.Ntt.GatheredRun.SrcStage
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source in place: the loop over the window's blocks

With its stage filled, a task takes the window's blocks from the last one to the first one.

- `blocks_start`: from the end of the gathering (511) to the head of the last block (`AtHeadW`, 528).
- `block_next`: from the end of a block (522) to the head of the block before it, or, after the window's first block, to
  the end of the task (160).
- `win_block_head`: from a block's head to its layers (`AtLayersW`): 547 for the window's first block, 590 for the
  others.

These parts write only the frame. `WLoop.move` keeps the loop's frame over writes to the other slots.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverAsm.Contract.Commit.TransformJobs (gpassWords)

set_option Elab.async false

@[expose] public section

/-- The window's blocks. -/
def GJob.nBlocks {κ : SrcKind} (y : GJob κ) : Nat := y.gp.held / y.gp.B

/-- **What each part of the loop over blocks keeps**, at a task `t`: the machine's frame registers and the frame. -/
structure InTaskW [Host] {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat)
    (len t : Nat) (st : MachineState) : Prop where
  rsp : rspOf st.data = fr m0 8
  df : st.data.df = false
  loop : WLoop y m0 cell line t st.data.dmem
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len

/-- **At a block's head** (528): the blocks from `u` on are done. The word at 88 is the block at this head. -/
structure AtHeadW [Host] (k : Nat) {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len t u : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 528)
  task : InTaskW y m0 cell line len t st
  r15 : reg st.data .r15 = y.pass
  r12 : reg st.data .r12 = y.ntt
  r11 : reg st.data .r11 = BitVec.ofNat 64 u
  first : WordAt st.data.dmem (fr m0 160) 8 y.gp.firstBlock
  idx : WordAt st.data.dmem (fr m0 88) 8 (u - 1)

/-- The word of the window at which the rows of the task `t` start in the block `bl`. -/
def GJob.placeW {κ : SrcKind} (y : GJob κ) (bl t : Nat) : Nat :=
  (t + y.gp.B * bl - y.gp.firstRow) * y.gp.numNtts

/-- **At the layers of the block `bl`**, at the directive `i`. -/
structure AtLayersW [Host] (k i : Nat) {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len t bl : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  task : InTaskW y m0 cell line len t st
  r15 : reg st.data .r15 = y.pass
  r12 : reg st.data .r12 = y.ntt
  r11 : reg st.data .r11 = BitVec.ofNat 64 bl
  r13 : reg st.data .r13 = BitVec.ofNat 64 y.gp.B
  r14 : reg st.data .r14 = BitVec.ofNat 64 (y.placeW bl t)
  first : WordAt st.data.dmem (fr m0 160) 8 y.gp.firstBlock
  idx : WordAt st.data.dmem (fr m0 88) 8 bl
  cur : WordAt st.data.dmem (fr m0 112) 8 bl
  base : WordAt st.data.dmem (fr m0 24) 8 y.w.toNat
  width : WordAt st.data.dmem (fr m0 40) 8 y.gp.numNtts
  row : WordAt st.data.dmem (fr m0 48) 8 y.gp.firstRow

/-- A part that writes only the frame. -/
structure FrameOnly (m0 : MachineData) (d d' : DataMem) : Prop where
  kept : Kept d d'
  same : SameOutside d d' (InRange (fr m0 0) 520)

/-- The environment with the pass's address in the frame only. -/
def envV {κ : SrcKind} (y : GJob κ) (m0 d : MachineData) : Env :=
  { Env.ofMachine d [(fr m0 0, 520), (y.pass, 193)] with roRegions := [1] }

/-- The environment of a block's head. -/
def envHW {κ : SrcKind} (y : GJob κ) (m0 d : MachineData) : Env :=
  { Env.ofMachine d [(fr m0 0, 520), (y.pass, 193), (y.win, 40), (y.basep, 8)] with roRegions := [1, 2, 3] }

end

public section

/-! ## A walk over the frame -/

section
variable [Kraken.Labels] {env : Env} {S : SState} {m m0 : MachineData} {rs : List (Nat × Nat)} {ws : List (Nat × Sym)}

/-- A slot that the walk wrote. -/
theorem frame_word (hm : Match env S m) (hb0 : env.regions[0]? = some (fr m0 0, 520))
    (h : slotsOk 520 rs ws S = true) {o : Nat} {e : Sym} {v : BitVec 64} (hw : (o, e) ∈ ws) (ho : o + 8 ≤ 520)
    (he : e.eval env = v) : WordAt m.dmem (fr m0 o) 8 v.toNat := by
  have h := wrote_word hm hb0 ho ((slots_get h).1 (o, e) hw) he
  rwa [fr_add, Nat.zero_add] at h

/-- A byte of the frame that the walk did not write. -/
theorem frame_kept (hm : Match env S m) (hb0 : env.regions[0]? = some (fr m0 0, 520))
    (h : slotsOk 520 rs ws S = true) {o : Nat} (ho : o < 520)
    (hw : ∀ ab ∈ rs ++ ws.map fun w => (w.1, w.1 + 8), ¬ (ab.1 ≤ o ∧ o < ab.2)) :
    m.dmem.get? (fr m0 o) = env.mem0.get? (fr m0 o) := by
  have h := keep_byte hm hb0 (slots_get h).2.2 ho hw
  rwa [fr_add, Nat.zero_add] at h

/-- The walk wrote only the frame. -/
theorem frame_only (hm : Match env S m) (hwf : env.WFRo) (hb0 : env.regions[0]? = some (fr m0 0, 520))
    (h : slotsOk 520 rs ws S = true) : FrameOnly m0 env.mem0 m.dmem :=
  ⟨hm.kept_ro hwf, fun q hq => by
    refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf (slots_get h).2.1 fun r hr b n hb hin => hq ?_
    obtain rfl := List.mem_singleton.mp hr
    rw [hb0] at hb
    cases hb
    exact hin⟩

/-- A word of the frame, as the walk loads it. -/
theorem frame_load (hb0 : env.regions[0]? = some (fr m0 0, 520)) {o v : Nat} (h : WordAt env.mem0 (fr m0 o) 8 v) :
    env.load 0 o 8 = BitVec.ofNat 64 v := by
  refine ProverX64V3Clmul.Trace.eval_load ?_
  rw [Env.base_eq hb0, fr_add, Nat.zero_add]
  exact h

end

section
variable [Kraken.Labels] {κ : SrcKind} {y : GJob κ} {m0 : MachineData} {cell : BitVec 64} {line : BitVec 64 × Nat}
  {t : Nat}

omit [Kraken.Labels] in
/-- **The slots that hold the loop's frame.** -/
theorem winWords_at {w : Nat × BitVec 64} (hw : w ∈ winWords y m0 cell line) :
    (w.1 = 32 ∨ (56 ≤ w.1 ∧ w.1 + 8 ≤ 88) ∨ w.1 = 104 ∨ w.1 = 152 ∨ (168 ≤ w.1 ∧ w.1 + 8 ≤ 264) ∨ 464 ≤ w.1) ∧
      w.1 + 8 ≤ 512 := by
  simp only [winWords, keptWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp only <;> decide

omit [Kraken.Labels] in
/-- **The loop's frame survives** a change of the other slots. -/
theorem WLoop.move {d d' : DataMem} (h : WLoop y m0 cell line t d)
    (hs : ∀ o, o < 520 → (o = 23 ∨ (32 ≤ o ∧ o < 40) ∨ (56 ≤ o ∧ o < 88) ∨ (104 ≤ o ∧ o < 112) ∨
      (152 ≤ o ∧ o < 160) ∨ (168 ≤ o ∧ o < 264) ∨ 464 ≤ o) → d'.get? (fr m0 o) = d.get? (fr m0 o)) :
    WLoop y m0 cell line t d' := by
  have slot : ∀ {o v : Nat}, WordAt d (fr m0 o) 8 v → (∀ i < 8, d'.get? (fr m0 (o + i)) = d.get? (fr m0 (o + i))) →
      WordAt d' (fr m0 o) 8 v := fun hw he => hw.of_agree fun i hi => by
    rw [fr_add]
    exact he i hi
  refine ⟨fun w hw => slot (h.words w hw) fun i hi => ?_, slot h.task fun i hi => hs _ (by omega) (by omega),
    (hs 23 (by decide) (.inl rfl)).trans h.strm, fun hy => slot (h.scrAl hy) fun i hi => hs _ (by omega) (by omega),
    fun hy => slot (h.stageAl hy) fun i hi => hs _ (by omega) (by omega), fun j hj => ?_⟩
  · obtain ⟨h1, h2⟩ := winWords_at hw
    exact hs _ (by omega) (by omega)
  · have e := hs (512 + j) (by omega) (by omega)
    rw [← fr_add, fr_top] at e
    exact e.trans (h.ret j hj)

/-- The pass's words with the blocks. -/
theorem GJob.Inv.wblocks {d : DataMem} (h : y.Inv d) :
    WordAt d (y.pass + BitVec.ofNat 64 112) 8 y.gp.firstBlock ∧
      WordAt d (y.pass + BitVec.ofNat 64 120) 8 (y.gp.firstBlock + y.nBlocks) := by
  obtain ⟨⟨-, -, -, -, -, hw, -⟩, -⟩ := h
  have w : ∀ (i o v : Nat), (gpassWords y.gp y.src y.stream)[i]? = some (o, v) →
      WordAt d (y.pass + BitVec.ofNat 64 o) 8 v := fun i o v hi =>
    ProverAsm.Bus.X64.wordAt_of_usizeAt (hw (o, v) (List.mem_of_getElem? hi))
  exact ⟨w 8 112 _ rfl, w 9 120 _ rfl⟩

end

/-- One less, as the code computes it with `leaq -1`. -/
theorem dec_add {a : Nat} (h : 0 < a) (ha : a < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (a - 1) := by
  rw [ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ## The runs -/

section
variable [Host] {κ : SrcKind} {y : GJob κ} {k N : Nat} {m0 : MachineData} {cell : BitVec 64} {line : BitVec 64 × Nat}
  {len t u : Nat} {Rd Wr : BitVec 64 → Prop} {st : MachineState}

/-- The loop's state after a walk that wrote only the frame. -/
theorem InTaskW.move (A : InTaskW y m0 cell line len t st) {s : MachineState}
    (hF : FrameOnly m0 st.data.dmem s.data.dmem)
    (hap : ∀ q, InRange cell scratchCellBytes q → ¬ InRange (fr m0 0) 520 q) (hsp : rspOf s.data = fr m0 8)
    (hdf : s.data.df = false) (hL : WLoop y m0 cell line t s.data.dmem) : InTaskW y m0 cell line len t s :=
  ⟨hsp, hdf, hL, scratchF_congr A.scr (fun q hq => hF.same q (hap q hq)) fun i hi =>
    hF.kept _ (A.scr.2.2.2.2.2.2.2.1 i hi)⟩

/-- The regions of `envV` are well formed. -/
theorem envV_wf {d : MachineData} (h0 : StackOk m0 N) (hN : 512 ≤ N)
    (hst : ∀ q, scratchRet m0 N q → (d.dmem.get? q).isSome) (E : WinReads y m0 N d.dmem Rd) : (envV y m0 d).WFRo := by
  refine Env.wf_of_ro ⟨⟨fun i hi => hst _ (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi)), frame_nw h0 hN⟩,
    E.pass, trivial⟩ fun r r' x x' n n' hr hne h1 h2 => ?_
  have h3 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
  have h4 : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
  rcases (show r = 1 ∨ (r = 0 ∧ r' = 1) by omega) with rfl | ⟨rfl, rfl⟩
  · exact absurd List.mem_cons_self hr
  · cases h1
    cases h2
    exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inl hq)).1

/-- The accesses of a walk over `envV`. -/
theorem envV_acc {d : MachineData} (h0 : StackOk m0 N) (hN : 512 ≤ N) (E : WinReads y m0 N d.dmem Rd)
    (hRd : ∀ q, scratchRet m0 N q → Rd q) (hWr : ∀ q, scratchRet m0 N q → Wr q) :
    (∀ (r : Nat) (a : BitVec 64) (n : Nat), (envV y m0 d).regions[r]? = some (a, n) → ∀ i < n,
      Rd (a + BitVec.ofNat 64 i)) ∧
    ∀ (r : Nat) (a : BitVec 64) (n : Nat), (envV y m0 d).regions[r]? = some (a, n) → r ∉ (envV y m0 d).roRegions →
      ∀ i < n, Wr (a + BitVec.ofNat 64 i) := by
  refine ⟨fun r a n hb i hi => ?_, fun r a n hb hr i hi => ?_⟩
  · rcases r with _ | _ | r
    · cases hb
      exact hRd _ (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi))
    · cases hb
      exact (E.off _ (.inl (ProverAsm.Runtime.inRange_ofLt hi))).2
    · simp [envV, Env.ofMachine] at hb
  · rcases r with _ | _ | r
    · cases hb
      exact hWr _ (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi))
    · exact absurd List.mem_cons_self hr
    · simp [envV, Env.ofMachine] at hb

/-- The state of the walks over `envV`. -/
theorem envV_match (A : InTaskW y m0 cell line len t st) : Match (envV y m0 st.data) sSaved st.data := by
  refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
  · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 8
    rw [show reg st.data .rsp = _ from A.rsp]
    exact (fr_add m0 0 8).symm
  · show (envV y m0 st.data).load 0 32 8 = y.pass + BitVec.ofInt 64 0
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
    exact (frame_load (m0 := m0) rfl (A.loop.words (32, y.pass) (by simp [winWords, keptWords]))).trans
      (ProverX64V3Clmul.Trace.ofNat_toNat' _)

/-- **From the filled stage to the window's last block**, for a window with a block. -/
theorem blocks_start (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (h0 : StackOk m0 N)
    (hN : 512 ≤ N) (hst : ∀ q, scratchRet m0 N q → (st.data.dmem.get? q).isSome)
    (hap : ∀ q, InRange cell scratchCellBytes q → ¬ InRange (fr m0 0) 520 q) (hI : y.Inv st.data.dmem)
    (E : WinReads y m0 N st.data.dmem Rd) (hRd : ∀ q, scratchRet m0 N q → Rd q) (hWr : ∀ q, scratchRet m0 N q → Wr q)
    (hB : 0 < y.nBlocks) (hpc : st.pc = Host.addrOf (k + 511)) (A : InTaskW y m0 cell line len t st) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s => FrameOnly m0 st.data.dmem s.data.dmem ∧
      AtHeadW k y m0 cell line len t (y.gp.firstBlock + y.nBlocks) s) st := by
  obtain ⟨S0, S1, hw, hs, hr⟩ := wWBlocks_run
  simp only [regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨r1, r2, r3, r4⟩ := hr
  obtain ⟨i1, i2⟩ := hI.wblocks
  have l1 := ProverX64V3Clmul.Trace.lt_of_wordAt i1
  have l2 := ProverX64V3Clmul.Trace.lt_of_wordAt i2
  have hb0 : (envV y m0 st.data).regions[0]? = some (fr m0 0, 520) := rfl
  have hwf := envV_wf h0 hN hst E
  obtain ⟨hR, hW⟩ := envV_acc (Wr := Wr) h0 hN E hRd hWr
  have v1 : (envV y m0 st.data).load 1 112 8 = BitVec.ofNat 64 y.gp.firstBlock := ProverX64V3Clmul.Trace.eval_load i1
  have v2 : (envV y m0 st.data).load 1 120 8 = BitVec.ofNat 64 (y.gp.firstBlock + y.nBlocks) :=
    ProverX64V3Clmul.Trace.eval_load i2
  have word : ∀ w ∈ winWords y m0 cell line, (envV y m0 st.data).load 0 w.1 8 = w.2 := fun w hw =>
    (frame_load (m0 := m0) hb0 (A.loop.words w hw)).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  refine walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial⟩ hR hW hpc (envV_match A) ⟨?_, ?_, trivial⟩
  · -- the window has a block
    rintro s ⟨-, hcs, -⟩
    exfalso
    have h : (!((low .W64 ((envV y m0 st.data).load 1 112 8)).ult (low .W64 ((envV y m0 st.data).load 1 120 8)))) =
      true := hcs.1
    rw [low_W64, low_W64, v1, v2, Bool.not_eq_true'] at h
    have h1 : ¬ (BitVec.ofNat 64 y.gp.firstBlock).toNat < (BitVec.ofNat 64 (y.gp.firstBlock + y.nBlocks)).toNat :=
      of_decide_eq_false h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at h1
    omega
  · rintro s ⟨hm, -, hpc'⟩
    have hm : Match (envV y m0 st.data) S1 s.data := hm
    have hF : FrameOnly m0 st.data.dmem s.data.dmem := frame_only hm hwf hb0 hs
    have hL : WLoop y m0 cell line t s.data.dmem := A.loop.move fun o ho ho' => frame_kept hm hb0 hs ho (by
      simp only [List.map_cons, List.map_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ab (rfl | rfl) <;> simp only <;> omega)
    refine .done _ ⟨hF, hpc', A.move hF hap ((hm.regs .rsp _ r1).trans (fr_add m0 0 8)) (hm.df.trans A.df) hL,
      (hm.regs .r15 _ r2).trans (word (32, y.pass) (by simp [winWords, keptWords])),
      (hm.regs .r12 _ r3).trans (word (168, y.ntt) (by simp [winWords, keptWords])), (hm.regs .r11 _ r4).trans v2, ?_,
      ?_⟩
    · have h := frame_word hm hb0 hs (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) v1
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l1] at h
    · have hv : (Sym.bin .add .W64 (.load 1 120 8) (.lit 18446744073709551615)).eval (envV y m0 st.data) =
          BitVec.ofNat 64 (y.gp.firstBlock + y.nBlocks - 1) := by
        show BinOp.apply .add .W64 ((envV y m0 st.data).load 1 120 8) (BitVec.ofNat 64 18446744073709551615) = _
        rw [v2]
        exact dec_add (by omega) l2
      have h := frame_word hm hb0 hs List.mem_cons_self (by decide) hv
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h

/-- **From the end of the block `u`**: the head of the block before it, or the end of the task (160) after the window's
first block. -/
theorem block_next (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (h0 : StackOk m0 N)
    (hN : 512 ≤ N) (hst : ∀ q, scratchRet m0 N q → (st.data.dmem.get? q).isSome)
    (hap : ∀ q, InRange cell scratchCellBytes q → ¬ InRange (fr m0 0) 520 q)
    (E : WinReads y m0 N st.data.dmem Rd) (hRd : ∀ q, scratchRet m0 N q → Rd q) (hWr : ∀ q, scratchRet m0 N q → Wr q)
    (hpc : st.pc = Host.addrOf (k + 522)) (A : InTaskW y m0 cell line len t st) (h12 : reg st.data .r12 = y.ntt)
    (hfirst : WordAt st.data.dmem (fr m0 160) 8 y.gp.firstBlock) (hcur : WordAt st.data.dmem (fr m0 112) 8 u)
    (hidx : WordAt st.data.dmem (fr m0 88) 8 u) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s => FrameOnly m0 st.data.dmem s.data.dmem ∧
      (y.gp.firstBlock < u → AtHeadW k y m0 cell line len t u s) ∧
      (u ≤ y.gp.firstBlock → s.pc = Host.addrOf (k + 160) ∧ InTaskW y m0 cell line len t s ∧
        reg s.data .r15 = y.pass ∧ reg s.data .r12 = y.ntt)) st := by
  obtain ⟨S1, hw, hs, hr⟩ := wWStep_run
  simp only [regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨r1, r2, r3, r4⟩ := hr
  have l1 := ProverX64V3Clmul.Trace.lt_of_wordAt hfirst
  have l2 := ProverX64V3Clmul.Trace.lt_of_wordAt hcur
  have hb0 : (envV y m0 st.data).regions[0]? = some (fr m0 0, 520) := rfl
  have hwf := envV_wf h0 hN hst E
  obtain ⟨hR, hW⟩ := envV_acc (Wr := Wr) h0 hN E hRd hWr
  have v1 : (envV y m0 st.data).load 0 160 8 = BitVec.ofNat 64 y.gp.firstBlock := frame_load (m0 := m0) hb0 hfirst
  have v2 : (envV y m0 st.data).load 0 112 8 = BitVec.ofNat 64 u := frame_load (m0 := m0) hb0 hcur
  have hcond : cOutW.eval (envV y m0 st.data) = !decide (y.gp.firstBlock < u) := by
    show (!((low .W64 ((envV y m0 st.data).load 0 160 8)).ult (low .W64 ((envV y m0 st.data).load 0 112 8)))) = _
    rw [low_W64, low_W64, v1, v2]
    show (!decide ((BitVec.ofNat 64 y.gp.firstBlock).toNat < (BitVec.ofNat 64 u).toNat)) = _
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2]
  -- what both ends share
  have fin : ∀ s : MachineState, Match (envV y m0 st.data) S1 s.data → FrameOnly m0 st.data.dmem s.data.dmem ∧
      InTaskW y m0 cell line len t s ∧ reg s.data .r15 = y.pass ∧ reg s.data .r12 = y.ntt ∧
      reg s.data .r11 = BitVec.ofNat 64 u ∧ WordAt s.data.dmem (fr m0 160) 8 y.gp.firstBlock ∧
      (y.gp.firstBlock < u → WordAt s.data.dmem (fr m0 88) 8 (u - 1)) := fun s hm => by
    have hF : FrameOnly m0 st.data.dmem s.data.dmem := frame_only hm hwf hb0 hs
    have hkeep : ∀ o, o < 520 → ¬ (88 ≤ o ∧ o < 96) → s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) :=
      fun o ho ho' => frame_kept hm hb0 hs ho (by
        simp only [List.map_cons, List.map_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro ab rfl
        exact ho')
    have hL : WLoop y m0 cell line t s.data.dmem := A.loop.move fun o ho ho' => hkeep o ho (by omega)
    refine ⟨hF, A.move hF hap ((hm.regs .rsp _ r1).trans (fr_add m0 0 8)) (hm.df.trans A.df) hL,
      (hm.regs .r15 _ r2).trans ((frame_load (m0 := m0) hb0 (A.loop.words (32, y.pass)
        (by simp [winWords, keptWords]))).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)),
      (hm.regs .r12 _ r3).trans h12, (hm.regs .r11 _ r4).trans v2, hfirst.of_agree fun i hi => ?_, fun hu => ?_⟩
    · rw [fr_add]
      exact hkeep _ (by omega) (by omega)
    · have hv : (Sym.bin .sub .W64 (.load 0 88 8) (.lit 1)).eval (envV y m0 st.data) = BitVec.ofNat 64 (u - 1) := by
        show BinOp.apply .sub .W64 ((envV y m0 st.data).load 0 88 8) (BitVec.ofNat 64 1) = _
        rw [frame_load (m0 := m0) hb0 hidx]
        exact ProverX64V3Clmul.Ntt.GatheredRun.sub_ofNat (by omega)
      have h := frame_word hm hb0 hs List.mem_cons_self (by decide) hv
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  refine walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial⟩ hR hW hpc (envV_match A) ⟨?_, ?_, trivial⟩
  · rintro s ⟨hm, hcs, hpc'⟩
    obtain ⟨f1, f2, f3, f4, -, -, -⟩ := fin s hm
    have h : (!decide (y.gp.firstBlock < u)) = true := hcond.symm.trans hcs.1
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact .done _ ⟨f1, fun h' => absurd h' h, fun _ => ⟨hpc', f2, f3, f4⟩⟩
  · rintro s ⟨hm, hcs, hpc'⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fin s hm
    have h : (!decide (y.gp.firstBlock < u)) = false := hcond.symm.trans hcs.1
    rw [Bool.not_eq_false', decide_eq_true_eq] at h
    exact .done _ ⟨f1, fun _ => ⟨hpc', f2, f3, f4, f5, f6, f7 h⟩, fun h' => absurd h (Nat.not_lt.mpr h')⟩

/-- **From a block's head to its layers**: 547 for the window's first block, 590 for the others. -/
theorem win_block_head {bl : Nat} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (h0 : StackOk m0 N) (hN : 512 ≤ N) (hst : ∀ q, scratchRet m0 N q → (st.data.dmem.get? q).isSome)
    (hap : ∀ q, InRange cell scratchCellBytes q → ¬ InRange (fr m0 0) 520 q) (hI : y.Inv st.data.dmem)
    (E : WinReads y m0 N st.data.dmem Rd) (hRd : ∀ q, scratchRet m0 N q → Rd q) (hWr : ∀ q, scratchRet m0 N q → Wr q)
    (hbl : bl < 2 ^ 64) (hf : y.gp.firstRow ≤ t + y.gp.B * bl) (A : AtHeadW k y m0 cell line len t (bl + 1) st) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s => FrameOnly m0 st.data.dmem s.data.dmem ∧
      AtLayersW k (if bl = y.gp.firstBlock then 547 else 590) y m0 cell line len t bl s) st := by
  obtain ⟨S1, hw, hs, hr⟩ := wWHead_run
  simp only [regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
  obtain ⟨-, i2, -, i4, i5⟩ := hI.wtask
  obtain ⟨i6, -⟩ := hI.wblocks
  have ib : WordAt st.data.dmem y.basep 8 y.w.toNat := ProverAsm.Bus.X64.wordAt_of_usizeAt hI.1.2.2.2.2.1
  have l1 := ProverX64V3Clmul.Trace.lt_of_wordAt i6
  have hb0 : (envHW y m0 st.data).regions[0]? = some (fr m0 0, 520) := rfl
  have hwf : (envHW y m0 st.data).WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi => hst _ (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi)), frame_nw h0 hN⟩,
      E.pass, E.recd, E.base, trivial⟩ fun r r' x x' n n' hr hne h1 h2 => ?_
    have h3 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have h4 : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr : r ∉ [1, 2, 3] := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain rfl : r = 0 := by omega
    cases h1
    rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl
    · cases h2
      exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inl hq)).1
    · cases h2
      exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inr (.inl hq))).1
    · cases h2
      exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inr (.inr (.inl hq)))).1
  have word : ∀ w ∈ winWords y m0 cell line, (envHW y m0 st.data).load 0 w.1 8 = w.2 := fun w hw =>
    (frame_load (m0 := m0) hb0 (A.task.loop.words w hw)).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  have hm0 : Match (envHW y m0 st.data) sLoop st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 8
      rw [show reg st.data .rsp = _ from A.task.rsp]
      exact (fr_add m0 0 8).symm
    · show reg st.data .r15 = y.pass + BitVec.ofInt 64 0
      rw [A.r15, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show (envHW y m0 st.data).load 0 224 8 = y.win + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact word (224, y.win) (by simp [winWords, keptWords])
    · show (envHW y m0 st.data).load 0 200 8 = y.basep + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact word (200, y.basep) (by simp [winWords, keptWords])
  -- the block and its place
  have vb : blkW.eval (envHW y m0 st.data) = BitVec.ofNat 64 bl := by
    show BinOp.apply .sub .W64 (reg st.data .r11) (BitVec.ofNat 64 1) = _
    rw [A.r11]
    exact sub_ofNat (Nat.le_add_left 1 bl)
  have v64 : (envHW y m0 st.data).load 0 64 8 = BitVec.ofNat 64 t := frame_load (m0 := m0) hb0 A.task.loop.task
  have v128 : (envHW y m0 st.data).load 1 128 8 = BitVec.ofNat 64 y.gp.B := ProverX64V3Clmul.Trace.eval_load i2
  have v112 : (envHW y m0 st.data).load 1 112 8 = BitVec.ofNat 64 y.gp.firstBlock :=
    ProverX64V3Clmul.Trace.eval_load i6
  have v16 : (envHW y m0 st.data).load 2 16 8 = BitVec.ofNat 64 y.gp.numNtts := ProverX64V3Clmul.Trace.eval_load i4
  have v24 : (envHW y m0 st.data).load 2 24 8 = BitVec.ofNat 64 y.gp.firstRow := ProverX64V3Clmul.Trace.eval_load i5
  have vw : (envHW y m0 st.data).load 3 0 8 = BitVec.ofNat 64 y.w.toNat := ProverX64V3Clmul.Trace.eval_load (by
    show WordAt st.data.dmem (y.basep + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact ib)
  have hplace : srcPlaceW.eval (envHW y m0 st.data) = BitVec.ofNat 64 (y.placeW bl t) := by
    show BinOp.apply .mul .W64 (BinOp.apply .sub .W64 (BinOp.apply .add .W64 ((envHW y m0 st.data).load 0 64 8)
      (BinOp.apply .mul .W64 ((envHW y m0 st.data).load 1 128 8) (blkW.eval (envHW y m0 st.data))))
        ((envHW y m0 st.data).load 2 24 8)) ((envHW y m0 st.data).load 2 16 8) = _
    rw [v64, v128, vb, v24, v16, ProverX64V3Clmul.Ntt.GatheredRun.mul_apply, ProverX64V3Clmul.Trace.add_apply,
      ← BitVec.ofNat_add, ProverX64V3Clmul.Ntt.GatheredRun.sub_ofNat hf, ProverX64V3Clmul.Ntt.GatheredRun.mul_apply]
    rfl
  have hcond : cOtherW.eval (envHW y m0 st.data) = !decide (bl = y.gp.firstBlock) := by
    show (!(low .W64 (blkW.eval (envHW y m0 st.data)) == low .W64 ((envHW y m0 st.data).load 1 112 8))) = _
    rw [low_W64, low_W64, vb, v112]
    refine congrArg (!·) ?_
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have e := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl, Nat.mod_eq_of_lt l1] at e
  -- what both ends share
  have fin : ∀ (s : MachineState) (i : Nat), Match (envHW y m0 st.data) S1 s.data → s.pc = Host.addrOf (k + i) →
      FrameOnly m0 st.data.dmem s.data.dmem ∧ AtLayersW k i y m0 cell line len t bl s := fun s i hm hpc' => by
    have hF : FrameOnly m0 st.data.dmem s.data.dmem := frame_only hm hwf hb0 hs
    have hkeep : ∀ o, o < 520 → ((o < 24 ∨ 32 ≤ o) ∧ (o < 40 ∨ 56 ≤ o) ∧ (o < 112 ∨ 120 ≤ o)) →
        s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o ho ho' => frame_kept hm hb0 hs ho (by
      simp only [List.map_cons, List.map_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ab (rfl | rfl | rfl | rfl) <;> simp only <;> omega)
    have hL : WLoop y m0 cell line t s.data.dmem := A.task.loop.move fun o ho ho' => hkeep o ho (by omega)
    -- a word that the head wrote
    have wr : ∀ (o v : Nat) (e : Sym), (o, e) ∈ [(24, Sym.load 3 0 8), (40, .load 2 16 8), (48, .load 2 24 8),
        (112, blkW)] → o + 8 ≤ 520 → v < 2 ^ 64 → e.eval (envHW y m0 st.data) = BitVec.ofNat 64 v →
        WordAt s.data.dmem (fr m0 o) 8 v := fun o v e hmem ho hv he => by
      have h := frame_word hm hb0 hs hmem ho he
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h
    refine ⟨hF, hpc', A.task.move hF hap ((hm.regs .rsp _ r1).trans (fr_add m0 0 8)) (hm.df.trans A.task.df) hL,
      (hm.regs .r15 _ r2).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _), (hm.regs .r12 _ r3).trans A.r12,
      (hm.regs .r11 _ r6).trans vb, (hm.regs .r13 _ r4).trans v128, (hm.regs .r14 _ r5).trans hplace,
      A.first.of_agree fun i hi => ?_, A.idx.of_agree fun i hi => ?_,
      wr 112 _ blkW (by simp) (by decide) hbl vb, wr 24 _ (.load 3 0 8) (by simp) (by decide) y.w.isLt vw,
      wr 40 _ (.load 2 16 8) (by simp) (by decide) (ProverX64V3Clmul.Trace.lt_of_wordAt i4) v16,
      wr 48 _ (.load 2 24 8) (by simp) (by decide) (ProverX64V3Clmul.Trace.lt_of_wordAt i5) v24⟩ <;>
    · rw [fr_add]
      exact hkeep _ (by omega) (by omega)
  refine walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial⟩ (fun r a n hb i hi => ?_) (fun r a n hb hr i hi => ?_) A.pc
    hm0 ⟨?_, ?_, trivial⟩
  · rcases r with _ | _ | _ | _ | r
    · cases hb
      exact hRd _ (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi))
    · cases hb
      exact (E.off _ (.inl (ProverAsm.Runtime.inRange_ofLt hi))).2
    · cases hb
      exact (E.off _ (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi)))).2
    · cases hb
      exact (E.off _ (.inr (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi))))).2
    · simp [envHW, Env.ofMachine] at hb
  · have hr : r ∉ [1, 2, 3] := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases r with _ | r
    · cases hb
      exact hWr _ (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi))
    · have h3 : r + 1 < 4 := (List.getElem?_eq_some_iff.mp hb).1
      omega
  · rintro s ⟨hm, hcs, hpc'⟩
    have h : (!decide (bl = y.gp.firstBlock)) = true := hcond.symm.trans hcs.1
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at h
    rw [ite_eq_right h]
    exact .done _ (fin s 590 hm hpc')
  · rintro s ⟨hm, hcs, hpc'⟩
    have h : (!decide (bl = y.gp.firstBlock)) = false := hcond.symm.trans hcs.1
    rw [Bool.not_eq_false', decide_eq_true_eq] at h
    rw [ite_eq_left h]
    exact .done _ (fin s 547 hm hpc')

end

end

#guard_axioms blocks_start
#guard_axioms block_next
#guard_axioms win_block_head

end ProverX64V3Clmul.Ntt.GatheredRun
