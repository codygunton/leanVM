module

public import ProverAsm.Whir.Rec.Zero.SetupKit
public import ProverAsm.Whir.Rec.Zero.SetupWalks
public import ProverAsm.Contract.Whir.RecCut
import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Whir.Rec.OpenFirst.Packet
import ProverAsm.Model.Whir.Recursive.LevelFacts
import ProverAsm.Heavy
import all ProverAsm.Whir.Rec.Zero.SetupWalks
import ProverAsm.Whir.Rec.Kit.OpenedZero

/-!
# The setup before the levels (x86-64)

`setup_first`: from the last free of the rounds of level `0` (directive 2123, `AtSetup`) to the end of that level's rounds (directive 2453, `AtFirst`): the code writes the sizes, the words of the committed witness
and the vector constants that the levels read.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Model.Transcript (Holds)
open ProverAsm.Model.Whir.Recursive (LevelState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The logarithm of the rows of the stack's codeword. -/
def rowsLog (a : RecArgs) : Nat := (a.levels.map (·.logInvRate)).headD 0 + a.μ - (a.levels.map (·.fold)).headD 0

/-- The words of the frame that the setup finds: the offset, the value. -/
def setupWords [Kraken.Labels] (a : RecArgs) (tb : BitVec 64) (s : LevelState) : List (Nat × Nat) :=
  [(928, a.levels.length), (680, rowsLog a), (160, a.nLanes - 1), (544, a.data.toNat), (2072, a.config.toNat), (7824, a.ps.toNat), (2064, a.levels.length), (88, 2 ^ s.mu), (368, a.nLanes), (736, 64),
    (536, (2 ^ 63 - 1) / 24), (2080, a.configBufs.folds.toNat), (2648, a.configBufs.rates.toNat), (8, (tb + addrOf inTaskDtpoffLabel).toNat)]

/-- **Directive 2123: the rounds of level `0` are done and their buffers freed**, in the state `s`; the level began in `before`. R12 is the folded polynomial's buffer, word 464 the weight's, R14 the number of lanes, RBP
the number of the scalars. -/
structure AtSetup [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (σ' : RtState) (own : List (BitVec 64 × Nat))
    (level : Whir.Level) (before s : LevelState) (m : MachineData) : Prop where
  kept : RecKept rt S σ T pool wp tb cell sc a m0 σ' own m
  lanes : reg m .r14 = BitVec.ofNat 64 a.nLanes
  r15 : reg m .r15 = BitVec.ofNat 64 64
  rbx : reg m .rbx = off a.data 8
  size : reg m .rbp = BitVec.ofNat 64 (2 ^ s.mu)
  words : ∀ w ∈ setupWords a tb s, FrWord m0 w.1 w.2 m
  poly : EsAt m.dmem (reg m .r12) s.p.toList ∧ Held own (reg m .r12) (24 * s.p.size) ∧ reg m .r12 ≠ 0 ∧ (reg m .r12).toNat % 8 = 0
  weight : ∃ ptr : BitVec 64, FrWord m0 464 ptr.toNat m ∧ EsAt m.dmem ptr s.w.toList ∧ Held own ptr (24 * s.w.size)
  rs : VecHeld own m.dmem (fr m0 688) s.rs
  transcript : ∃ sp pb, Holds s.ps.fs sp ∧ ProverStateAt m.dmem a.ps sp s.ps.proof s.ps.openings pb ∧ (∀ b ∈ pb.blocks, b ∈ own) ∧
    (([BitVec.ofNat 64 (wordOf m.dmem (fr m0 464) 8)] ++ [reg m .r12] ++ frBuf m0 688 696 m) ++ openedBufs a m0 0 m ++ pb.blocks.map (·.1)).Nodup ∧
    ∀ q ∈ ([BitVec.ofNat 64 (wordOf m.dmem (fr m0 464) 8)] ++ [reg m .r12] ++ frBuf m0 688 696 m) ++ openedBufs a m0 0 m, ∃ n, (q, n) ∈ own
  opened : RecOpened a m0 own 0 level before (2 ^ (s.mu + level.logInvRate)) m

/-- The ranges of the frame that the first part writes, and the last. -/
def limS : List (Nat × Nat × Nat) := [(0, 504, 528), (0, 600, 608), (0, 680, 696), (0, 736, 744), (0, 816, 824), (0, 920, 928), (0, 1688, 1696), (0, 2592, 2600), (0, 2616, 2624), (0, 2640, 2656), (0, 2888, 2976), (0, 3112, 3144)]
def limE : List (Nat × Nat × Nat) := [(0, 56, 64), (0, 192, 200), (0, 216, 224), (0, 288, 296), (0, 808, 816), (0, 824, 848), (0, 888, 920), (0, 928, 936), (0, 1960, 2072), (0, 2600, 2616), (0, 2624, 2640), (0, 3016, 3048)]

/-- The register holds `63` in its four low lanes. -/
def V63 (m : MachineData) : Prop := ∀ j, 64 * j < 512 → lane64 (m.zmms.get512 .mm0) j = if j < 4 then 63 else 0

end

theorem merge_low (x : BitVec 64) (y : BitVec 8) : low .W8 (x.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi8 : i < 8 := hi
  simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
  change (decide (i < 8) && (decide (i < 64) && ((x.drop 8) ++ y).getLsbD i)) = _
  rw [BitVec.getLsbD_append]
  simp [hi8, show i < 64 by omega]

/-- The numbers that the code computes from the number of lanes. -/
theorem lane_nums : ∀ n < 65, 1 ≤ n →
    UnOp.apply .neg .W64 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (wordOfInt (-n)) ∧
    BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * n) ∧
    BinOp.apply .sub .W64 (BitVec.ofNat 64 96) (BitVec.ofNat 64 (8 * n)) = BitVec.ofNat 64 (wordOfInt (96 - 8 * n)) ∧
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (n % 4) ∧
    UnOp.apply .neg .W64 (BitVec.ofNat 64 (n % 4)) = BitVec.ofNat 64 (wordOfInt (-(n % 4 : Nat))) ∧
    ext .W64 (((low .W64 (BitVec.ofNat 64 (n - 1))).setWidth 61).setWidth 64) = BitVec.ofNat 64 (n - 1) ∧
    BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (64 - n) := by decide +kernel

theorem lane_nums2 : ∀ n < 65, 1 ≤ n →
    BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551600) = BitVec.ofNat 64 (n / 16 * 16) ∧
    BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551612) = BitVec.ofNat 64 (n / 4 * 4) ∧
    BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n + 1) ∧
    BinOp.apply .add .W64 (BitVec.ofNat 64 (64 - n)) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (wordOfInt (64 - n - 1)) ∧
    BinOp.apply .mul .W64 (BitVec.ofNat 64 (n / 16 * 16)) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * (n / 16 * 16)) ∧
    BinOp.apply .mul .W64 (BitVec.ofNat 64 (n / 4 * 4)) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * (n / 4 * 4)) ∧
    BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n - 1) ∧
    BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (n - 1) ∧
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 (n - 1)) = BitVec.ofNat 64 (2 ^ (n - 1)) := by decide +kernel

theorem bzhi_61 {n : Nat} (h1 : 1 ≤ n) (hn : n < 65) (x : BitVec 64) : BinOp.apply .bzhi .W64 (BitVec.ofNat 64 (n - 1)) (BinOp.apply .merge .W8 x (BitVec.ofNat 64 61)) = BitVec.ofNat 64 (n - 1) := by
  have h : low .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 61)) = 61#8 := merge_low x _
  show ext .W64 (((low .W64 _).setWidth (low .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 61))).toNat).setWidth 64) = _
  rw [h]
  exact (lane_nums n hn h1).2.2.2.2.2.1

theorem v63_eval [Kraken.Labels] (env : Env) (j : Nat) : (vlaneAt [.lit 63, .lit 63, .lit 63, .lit 63] j).eval env = if j < 4 then 63 else 0 := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | rfl | rfl | h4
  iterate 4 rfl
  rw [ite_eq_right (by omega)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h4
  rfl

theorem v63_ok [Kraken.Labels] {m : MachineData} (h : V63 m) (env : Env) : VecOk env [.lit 63, .lit 63, .lit 63, .lit 63] (m.zmms.get512 .mm0) := fun j hj ↦ (h j hj).trans (v63_eval env j).symm

theorem v63_of [Kraken.Labels] {m : MachineData} {env : Env} (h : VecOk env [.lit 63, .lit 63, .lit 63, .lit 63] (m.zmms.get512 .mm0)) : V63 m := fun j hj ↦ (h j hj).trans (v63_eval env j)

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {R : MachineState → Prop} {level : Whir.Level} {before s : LevelState}

/-- What the walk over a constant gives, `o` the place of the four words. -/
def constOk (A : Cut2) (S0 : SState) (v o : Nat) : Bool :=
  writesWithin S0 [(0, o + 8, o + 40)] && S0.reg .rsp == some (.ptr 0 (8 : Nat)) && S0.vreg .mm0 == some [.lit 63, .lit 63, .lit 63, .lit 63] &&
    (List.range 4).all (fun i ↦ hasWord A S0 0 (o + 8 * i + 8) (.lit v)) && [Reg64.rcx, .rdx, .rdi, .r8, .r9, .r14, .r15].all fun r ↦ S0.reg r == some (.reg r)

/-- **A constant goes to four words of the frame.** -/
theorem const_step (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) {i j v o : Nat} {l : Label}
    {S0 : SState} (hw : run recCode [] [j] (atC i l v).i (atC i l v).S = some [⟨[], S0, .at j⟩]) (hc : constOk (atC i l v) S0 v o = true) (hl : (l, LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofNat v)) ∈ recTables)
    (hv : v < 2 ^ 64) (ho : o + 80 ≤ recFrame) (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) (h63 : V63 st.data)
    (hpc : st.pc = Host.addrOf (k + i)) (hr : Reaches s0 st)
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ' lines' own [(o, o + 32)] st'.data → (∀ i < 4, FrWord m0 (o + 8 * i) v st'.data) → V63 st'.data →
      (∀ r ∈ [Reg64.rcx, .rdx, .rdi, .r8, .r9, .r14, .r15], reg st'.data r = reg st.data r) → st'.pc = Host.addrOf (k + j) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  simp only [constOk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  obtain ⟨hX, hx⟩ := const_region hE hI htb hk hl hv
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [addrOf l]
  have hA : WideAt m0 recFrame [(addrOf l, 8)] (atC i l v) g := rfl
  refine seg_walk H hS hp hk hw hA hX hpc (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ hr ⟨fun s1 hl1 hr1 ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hx⟩⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact v63_ok h63 _
  obtain ⟨M, fw, rg, -⟩ := seg_leaf H hAr hS hk hA hX (fun _ h ↦ h) hl1 (f' := recFrame) (o := 8) c2 (by omega) c1 fun p hp' ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    exact .inl ⟨rfl, by show o + 40 + 40 ≤ recFrame; omega⟩
  refine cont s1 M (fun n hn ↦ ?_) (v63_of (hl1.1.vregs .mm0 _ c3)) (fun r hr ↦ rg r (beq_iff_eq.mp (List.all_eq_true.mp c5 r hr))) hl1.2.2 hr1
  have := fw (List.all_eq_true.mp c4 n (List.mem_range.mpr hn))
  rwa [show ((NativeRustcX64.Sym.lit v).eval ((atC i l v).envAt k g st.data)).toNat = v from nat64 hv] at this

/-- **The state at the end of the first level**, from the one at the setup, the words of the frame and the registers. `L`: what the setup writes. -/
theorem first_of (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) {m m' : MachineData} (hmu : s.mu < 59) (hps : s.p.size = 2 ^ s.mu) (h : AtSetup rt S σ T pool wp tb cell sc a m0 σ' own level before s m)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m) {L : List (Nat × Nat)}
    (X6 : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own recFrame σ' lines' own L m') (hc : ([8, 464, 688, 696, 704, 72, 448, 664, 560].all fun o ↦ clear L o) = true) (hc' : clear L 688 24 = true)
    (hfix : RecFixed a m0 m') (g184 : FrWord m0 184 (2 ^ s.mu) m') (g48 : FrWord m0 48 0 m') (b496 : FrWord m0 496 (2 ^ s.mu) m') (b504 : FrWord m0 504 (reg m .r12).toNat m') (b512 : FrWord m0 512 (2 ^ s.mu) m')
    (b1680 : FrWord m0 1680 (2 ^ 64 - 1) m') (r15 : (reg m' .r15).toNat = 2 ^ s.mu) (r9 : (reg m' .r9).toNat = 0) (rdx : FrWord m0 2056 (reg m' .rdx).toNat m') (rcx : FrWord m0 2048 (reg m' .rcx).toNat m') :
    AtFirst rt S σ T pool wp tb cell sc a m0 σ' own level before s m' := by
  have hp64 : 2 ^ s.mu < 2 ^ 59 := Nat.pow_lt_pow_right (by decide) hmu
  have cl : ∀ o ∈ [8, 464, 688, 696, 704, 72, 448, 664, 560], clear L o = true := fun o ho ↦ List.all_eq_true.mp hc o ho
  have hs := X6.same
  have hpsz : s.p.toList.length = 2 ^ s.mu := by rw [Array.length_toList, hps]
  obtain ⟨p1', p2', p3', p4'⟩ := h.poly
  have hpos : 0 < 2 ^ s.mu := Nat.two_pow_pos _
  have hvp : VecAt m'.dmem (fr m0 496) (reg m .r12) s.p.toList.length := by
    have w1 := word_nat b496
    have w3 := word_nat b512
    rw [hpsz]
    exact ProverAsm.Whir.Rec.Rounds.vec_of (cap := 2 ^ s.mu) (len := 2 ^ s.mu) w1 b504 w3 (by omega) (Nat.le_refl _) p3' p4'
  have hpolyE : EsAt m'.dmem (reg m .r12) s.p.toList := (Eqs.ofOwn hs p2').mono (by rw [Array.length_toList]) |>.es p1'
  obtain ⟨pw, w1, w2, w3⟩ := h.weight
  obtain ⟨pr, ⟨⟨q1', q2'⟩, q3'⟩⟩ := h.rs
  have hop : openedBufs a m0 0 m' = openedBufs a m0 0 m := by unfold openedBufs; rw [ite_eq_left rfl, ite_eq_left rfl]
  have hw464 := X6.word w1 (cl 464 (by simp)) (by decide)
  have hlev : levelBufs m0 m' = [BitVec.ofNat 64 (wordOf m.dmem (fr m0 464) 8)] ++ [reg m .r12] ++ frBuf m0 688 696 m := by
    have hne : ¬ wordOf m'.dmem (fr m0 184) 8 = 0 := by rw [g184.2]; exact Nat.pos_iff_ne_zero.mp hpos
    have e1 : frBuf m0 184 464 m' = [BitVec.ofNat 64 (wordOf m.dmem (fr m0 464) 8)] := by
      unfold frBuf bufAt
      rw [ite_eq_right hne, hw464.2, w1.2]
    have e2 : frBuf m0 496 504 m' = [reg m .r12] := by
      unfold frBuf
      rw [show fr m0 504 = off (fr m0 496) 8 from fr_off 496 8]
      exact bufAt_vec (by rw [hpsz]; exact hpos) hvp
    unfold levelBufs
    rw [e1, e2, frBuf_same X6.frame (cl 688 (by simp)) (cl 696 (by simp)) (by decide) (by decide)]
  obtain ⟨sp, pb, b1, b2, b3, b4, b5⟩ := h.transcript
  exact ⟨⟨⟨lines', X6.kept⟩, hfix, X6.word (h.words (8, _) (List.mem_of_getElem? (i := 13) rfl)) (cl 8 (by simp)) (by decide), ⟨sp, pb, b1, Eqs.proverState (Eqs.ofOwn X6.held (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) hs b3 b2, b3,
        by rw [hlev, hop]; exact b4, by rw [hlev, hop]; exact b5⟩,
      ⟨⟨_, ⟨hvp, hpolyE⟩, by rw [Array.length_toList]; exact p2'⟩, ⟨pr, ⟨(X6.frame.fr (o := 688) (n := 24) hc' (by decide)).vec q1', (Eqs.ofOwn hs q3').es q2'⟩, q3'⟩, pw, hw464,
        ((Eqs.ofOwn hs w3).mono (by rw [Array.length_toList])).es w2, w3⟩, ⟨_, by omega, g184⟩, fun _ ↦ b1680⟩,
    ProverAsm.Whir.Rec.Kit.opened_zero_keep hE hk X6.kept X6.frame hs (fun _ h ↦ h) h.opened (by rw [cl 72 (by simp), cl 448 (by simp), cl 664 (by simp), cl 560 (by simp)]; rfl) (by decide) (fun b hb _ ↦ hb), r15, r9, rdx, rcx, g48⟩

/-- The words of the `ProverData` at the entry, from byte 8 on. -/
def dv (a : RecArgs) (m0 : MachineData) (j : Nat) : BitVec 64 := BitVec.ofNat 64 (wordOf m0.dmem (off a.data (8 * (j + 1))) 8)

set_option maxHeartbeats 1600000 in
/-- **The setup before the levels.** Conditions not shown together: no state is given here that meets all the premises. -/
theorem setup_first (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hmu : s.mu < 59)
    (hps : s.p.size = 2 ^ s.mu) (h : AtSetup rt S σ T pool wp tb cell sc a m0 σ' own level before s st.data) (hpc : st.pc = Host.addrOf (k + 2123)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2453) ∧ AtFirst rt S σ T pool wp tb cell sc a m0 σ' own level before s st'.data ∧ Reaches s0 st') st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨lines', hk⟩ := h.kept
  obtain ⟨-, -, -, n1, n2, -, -⟩ := ProverAsm.Whir.Rec.OpenFirst.dom_facts hE
  have hl : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  obtain ⟨r1, -, r2⟩ := ProverAsm.Model.Whir.Recursive.ladder_range hl
  have hL64 := ProverAsm.Model.Whir.Recursive.ladder_length hl
  have hf := ladder_first _ r1 _ r2
  rw [hl, Option.all_some, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hf
  obtain ⟨hL1, hlg⟩ := hf
  have hlg : rowsLog a < 64 := hlg
  have hp64 : 2 ^ s.mu < 2 ^ 59 := Nat.pow_lt_pow_right (by decide) hmu
  have hn65 : a.nLanes < 65 := by omega
  obtain ⟨u1, u2, u3, u4, u5, -, u7⟩ := lane_nums _ hn65 n1
  obtain ⟨v1, v2, v3, v4, v5, v6, -⟩ := lane_nums2 _ hn65 n1
  have lw : ∀ {o v : Nat}, (o, v) ∈ setupWords a tb s → FrWord m0 o v st.data := fun hm ↦ h.words _ hm
  have w0 : ∀ o, o + 8 ≤ 168 → WordAt m0.dmem (off a.data o) 8 (BitVec.ofNat 64 (wordOf m0.dmem (off a.data o) 8)).toNat := fun o ho ↦ word_nat ⟨fun i hi ↦ by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hE.dataMap _ (by show o + i < 168; omega), rfl⟩
  have hrd : (a.data, proverDataBytes) ∈ a.regions.tail := by simp [RecArgs.regions]
  have hrc : (a.config, whirConfigBytes) ∈ a.regions.tail := by simp [RecArgs.regions]
  -- The words of the `ProverData`, in a template whose region 1 it is.
  have hD : ∀ {m : MachineData} {lines : Nat → BitVec 64 × Nat}, CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m → ∀ j < 20,
      WordAt m.dmem (a.data + BitVec.ofNat 64 (8 * (j + 1))) 8 (dv a m0 j).toNat := fun hk j hj ↦ (region_ok hE hk hrd (Nat.succ_pos _) hE.dataMap).2 (by show 8 * (j + 1) + 8 ≤ 168; omega) (w0 _ (by omega))
  -- Directive 2123.
  obtain ⟨rd, -⟩ := region_ok hE hk hrd (Nat.succ_pos _) hE.dataMap
  have hX : Extra S m0 st.data [(a.data, proverDataBytes)] := ⟨fun r hr ↦ List.mem_singleton.mp hr ▸ ⟨rd.map, rd.wrap, rd.pos⟩, fun r hr q hq ↦ (rd.off q (List.mem_singleton.mp hr ▸ hq)).1, List.pairwise_singleton _ _⟩
  let gS := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) ([a.data, BitVec.ofNat 64 a.levels.length, BitVec.ofNat 64 (rowsLog a), BitVec.ofNat 64 (a.nLanes - 1), 0, 0, 0, 0, 0, 0, 0, 0, 0] ++ (List.range 20).map (dv a m0))
  have hgS : ∀ j < 20, gS (31 + j) = dv a m0 j := fun j hj ↦ by
    show (if 31 + j = 17 then _ else if 31 + j < 100 then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show 31 + j - 18 = j + 13 by omega]
    simp [hj]
  have hAS : WideAt m0 recFrame [(a.data, proverDataBytes)] atS gS := rfl
  refine seg_walk H hS hp hk wS hAS hX hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ ?_) ⟨trivial, trivial⟩ hr ⟨fun t1 hl1 q1 ↦ ?_, trivial⟩
  · simp only [atS, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr h.rbx)
  · rcases List.mem_append.mp hw with hw | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (lw (by simp [setupWords]))⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (lw (by simp [setupWords]))⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (lw (by simp [setupWords]))⟩⟩
      · refine ⟨rfl, .inl ⟨rfl, by decide, ?_⟩⟩
        rw [show (NativeRustcX64.Sym.ptr 1 0).eval (atS.envAt k gS st.data) = a.data from BitVec.add_zero _]
        exact lw (by simp [setupWords])
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have hj := List.mem_range.mp hj
      refine ⟨rfl, .inr ⟨0, _, rfl, rfl, ?_⟩⟩
      rw [show (NativeRustcX64.Sym.var (31 + j)).eval (atS.envAt k gS st.data) = _ from hgS j hj]
      exact hD hk j hj
  · simp only [atS, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact wide_aligned H hAS (by decide) (by omega) (o := 2912) (by decide) (by decide)
    · exact wide_aligned H hAS (by decide) (by omega) (o := 2896) (by decide) (by decide)
    · exact wide_aligned H hAS (by decide) (by omega) (o := 2880) (by decide) (by decide)
  obtain ⟨M1, fw1, rg1, -⟩ := seg_leaf H hAr hS hk hAS hX (fun _ h ↦ h) hl1 (f' := recFrame) (o := 8) rfl (by omega) (lim := limS) (by decide +kernel) fun p hp' ↦ .inl ((by decide : ∀ p ∈ limS, p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) p hp')
  have hwS : ([(2928, 0), (2936, 1), (2944, 2), (2952, 3), (2960, 4), (592, 5), (808, 6), (2912, 7), (2920, 8), (912, 8), (2896, 10), (2904, 11), (2880, 13), (2888, 14), (3104, 16), (3112, 17), (3120, 18), (3128, 19)].all
      fun x ↦ Nat.blt x.2 20 && hasWord atS wS.S0 0 (x.1 + 8) (.var (31 + x.2))) = true := by decide +kernel
  have hdv : ∀ j, (dv a m0 j).toNat = wordOf m0.dmem (off a.data (8 * (j + 1))) 8 := fun j ↦ nat64 (wordOf_lt _ _)
  have d1 : ∀ x ∈ [(2928, 0), (2936, 1), (2944, 2), (2952, 3), (2960, 4), (592, 5), (808, 6), (2912, 7), (2920, 8), (912, 8), (2896, 10), (2904, 11), (2880, 13), (2888, 14), (3104, 16), (3112, 17), (3120, 18), (3128, 19)],
      FrWord m0 x.1 (wordOf m0.dmem (off a.data (8 * (x.2 + 1))) 8) t1.data := fun x hx ↦ by
    have h1 := List.all_eq_true.mp hwS x hx
    rw [Bool.and_eq_true, Nat.blt_eq] at h1
    have h2 := fw1 h1.2
    rwa [show (NativeRustcX64.Sym.var (31 + x.2)).eval (atS.envAt k gS st.data) = _ from hgS _ h1.1, hdv] at h2
  have e8 : reg t1.data .r8 = BitVec.ofNat 64 (a.nLanes / 16 * 16) := by
    rw [rg1 .r8 rfl]; show BinOp.apply .and .W64 (reg st.data .r14) _ = _; rw [h.lanes]; exact v1
  have e9 : reg t1.data .r9 = BitVec.ofNat 64 (a.nLanes / 4 * 4) := by
    rw [rg1 .r9 rfl]; show BinOp.apply .and .W64 (reg st.data .r14) _ = _; rw [h.lanes]; exact v2
  have e14 : reg t1.data .r14 = BitVec.ofNat 64 a.nLanes := (rg1 .r14 rfl).trans h.lanes
  have e15 : reg t1.data .r15 = BitVec.ofNat 64 64 := (rg1 .r15 rfl).trans h.r15
  have edi : reg t1.data .rdi = BitVec.ofNat 64 (64 - a.nLanes) := by
    rw [rg1 .rdi rfl]; show BinOp.apply .sub .W64 (reg st.data .r15) (reg st.data .r14) = _; rw [h.lanes, h.r15]; exact u7
  have edx : reg t1.data .rdx = BitVec.ofNat 64 (2 ^ rowsLog a) := by
    rw [rg1 .rdx rfl]; exact (lane_nums2 (rowsLog a + 1) (by omega) (by omega)).2.2.2.2.2.2.2.2
  have ecx : reg t1.data .rcx = a.data := (rg1 .rcx rfl).trans (BitVec.add_zero _)
  have fv : ∀ {o n : Nat} {v : NativeRustcX64.Sym}, hasWord atS wS.S0 0 (o + 8) v = true → v.eval (atS.envAt k gS st.data) = BitVec.ofNat 64 n → n < 2 ^ 64 → FrWord m0 o n t1.data := fun h1 h2 h3 ↦ by
    have h4 := fw1 h1
    rwa [h2, nat64 h3] at h4
  have i64 : ∀ i : Int, wordOfInt i < 2 ^ 64 := fun i ↦ BitVec.isLt _
  have b728 : FrWord m0 728 (a.levels.length - 1) t1.data := fv (v := .bin .sub .W64 (.var 19) (.lit 1)) (by decide +kernel) ((lane_nums2 _ (by omega) hL1).2.2.2.2.2.2.1) (by omega)
  have b680 : FrWord m0 680 (8 * a.nLanes) t1.data := fv (v := .bin .mul .W64 (.reg .r14) (.lit 8)) (by decide +kernel) (by show BinOp.apply .mul .W64 (reg st.data .r14) _ = _; rw [h.lanes]; exact u2) (by omega)
  have b672 : FrWord m0 672 (a.nLanes % 4) t1.data := fv (v := .bin .and .W32 (.un .trunc .W32 (.reg .r14)) (.lit 3)) (by decide +kernel)
    (by show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg st.data .r14)) _ = _; rw [h.lanes]; exact u4) (by omega)
  have b2632 : FrWord m0 2632 (wordOfInt (-(a.nLanes % 4 : Nat))) t1.data := fv (v := .un .neg .W64 (.bin .and .W32 (.un .trunc .W32 (.reg .r14)) (.lit 3))) (by decide +kernel)
    (by show UnOp.apply .neg .W64 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg st.data .r14)) (BitVec.ofNat 64 3)) = _; rw [h.lanes, u4]; exact u5) (i64 _)
  have b2584 : FrWord m0 2584 (wordOfInt (96 - 8 * a.nLanes)) t1.data := fv (v := .bin .sub .W64 (.lit 96) (.bin .mul .W64 (.reg .r14) (.lit 8))) (by decide +kernel)
    (by show BinOp.apply .sub .W64 _ (BinOp.apply .mul .W64 (reg st.data .r14) (BitVec.ofNat 64 8)) = _; rw [h.lanes, u2]; exact u3) (i64 _)
  have b2608 : FrWord m0 2608 (wordOfInt (-a.nLanes)) t1.data := fv (v := .un .neg .W64 (.reg .r14)) (by decide +kernel) (by show UnOp.apply .neg .W64 (reg st.data .r14) = _; rw [h.lanes]; exact u1) (i64 _)
  have b2640 : FrWord m0 2640 (a.nLanes - 1) t1.data := fv (v := .bin .bzhi .W64 (.var 21) (.bin .merge .W8 (.var 39) (.lit 61))) (by decide +kernel) (bzhi_61 n1 hn65 _) (by omega)
  have b1680 : FrWord m0 1680 (2 ^ 64 - 1) t1.data := fv (v := .lit 18446744073709551615) (by decide +kernel) rfl (by decide)
  have b496 : FrWord m0 496 (2 ^ s.mu) t1.data := fv (v := .reg .rbp) (by decide +kernel) h.size (by omega)
  have b512 : FrWord m0 512 (2 ^ s.mu) t1.data := fv (v := .reg .rbp) (by decide +kernel) h.size (by omega)
  have b504 : FrWord m0 504 (reg st.data .r12).toNat t1.data := fw1 (v := .reg .r12) (by decide +kernel)
  -- The constants, directives 2174 to 2181.
  have tm : ∀ {x : Label × List UInt8}, x ∈ recTables.take 8 → x ∈ recTables := fun h ↦ List.mem_of_mem_take h
  obtain ⟨hX0, hx0⟩ := const_region hE hI htb M1.kept (l := ".LCPI660_6") (v := 63) (tm (by decide)) (by decide)
  let g0 := gv t1.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [addrOf ".LCPI660_6"]
  have hA0 : WideAt m0 recFrame [(addrOf ".LCPI660_6", 8)] atC0 g0 := rfl
  refine seg_walk H hS hp M1.kept wC0 hA0 hX0 hl1.2.2 (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ q1 ⟨fun t2 hl2 q2 ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hx0⟩⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  obtain ⟨M2, -, rg2, -⟩ := seg_leaf H hAr hS M1.kept hA0 hX0 (fun _ h ↦ h) hl2 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
  refine const_step hE hI htb hp hS wC1 (v := 4) (o := 2976) (by decide +kernel) (tm (by decide)) (by decide) (by decide) M2.kept (v63_of (hl2.1.vregs .mm0 _ rfl)) hl2.2.2 q2 fun t3 M3 c3 z3 k3 p3 q3 ↦ ?_
  refine const_step hE hI htb hp hS wC2 (v := 8) (o := 3072) (by decide +kernel) (tm (by decide)) (by decide) (by decide) M3.kept z3 p3 q3 fun t4 M4 c4 z4 k4 p4 q4 ↦ ?_
  refine const_step hE hI htb hp hS wC3 (v := 12) (o := 3040) (by decide +kernel) (tm (by decide)) (by decide) (by decide) M4.kept z4 p4 q4 fun t5 M5 c5 z5 k5 p5 q5 ↦ ?_
  have N5 := ((M2.trans_keep M3).trans_keep M4).trans_keep M5
  have X5 := M1.trans_keep N5
  have kr : ∀ r ∈ [Reg64.rcx, .rdx, .rdi, .r8, .r9, .r14, .r15], reg t5.data r = reg t1.data r := fun r hr ↦ (k5 r hr).trans ((k4 r hr).trans ((k3 r hr).trans (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rg2 .rcx (v := .reg .rcx) rfl, rg2 .rdx (v := .reg .rdx) rfl, rg2 .rdi (v := .reg .rdi) rfl, rg2 .r8 (v := .reg .r8) rfl, rg2 .r9 (v := .reg .r9) rfl, rg2 .r14 (v := .reg .r14) rfl, rg2 .r15 (v := .reg .r15) rfl])))
  -- Directive 2181.
  obtain ⟨⟨⟨_, x1, x2, x3, -⟩, -⟩, ⟨⟨_, y1, y2, y3, -⟩, -⟩, hq1, hq2, -⟩ : WhirConfigAt m0.dmem a.config a.configBufs a.levels := hE.pre.2.2.2.2.2.2.1
  have hcm : Mapped m0.dmem a.config whirConfigBytes := mapped_words (n := 8) fun j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, by rw [show off a.config (8 * 0) = a.config from BitVec.add_zero _]; exact x1⟩
    · exact ⟨_, x2⟩
    · exact ⟨_, x3⟩
    · exact ⟨_, y1⟩
    · exact ⟨_, by have := y2; rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this⟩
    · exact ⟨_, by have := y3; rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this⟩
    · exact ⟨_, hq1⟩
    · exact ⟨_, hq2⟩
  obtain ⟨rd5, -⟩ := region_ok hE X5.kept hrd (Nat.succ_pos _) hE.dataMap
  obtain ⟨rc5, wc5⟩ := region_ok hE X5.kept hrc (Nat.succ_pos _) hcm
  let gE := gv t5.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) ([a.data, a.config, 0, 0, a.ps, BitVec.ofNat 64 a.levels.length, BitVec.ofNat 64 (2 ^ s.mu), 0, 0, 0, a.configBufs.queries, BitVec.ofNat 64 a.levels.length, 0] ++
    (List.range 20).map (dv a m0))
  have hgE : ∀ j < 20, gE (31 + j) = dv a m0 j := fun j hj ↦ by
    show (if 31 + j = 17 then _ else if 31 + j < 100 then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show 31 + j - 18 = j + 13 by omega]
    simp [hj]
  have hAE : Reads atE recFrame 8 S m0 t5.data.dmem gE [(a.data, proverDataBytes), (a.config, whirConfigBytes)] := ⟨rfl, fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [rd5, rc5], List.pairwise_pair.mpr (regions_apart hE), by decide⟩
  have x5 : ∀ {o v : Nat}, (o, v) ∈ setupWords a tb s → clear (frOf limS ++ (frOf [] ++ [(2976, 2976 + 32)] ++ [(3072, 3072 + 32)] ++ [(3040, 3040 + 32)])) o = true → o + 8 ≤ frN → FrWord m0 o v t5.data := fun hm hc ho ↦ X5.word (lw hm) hc ho
  refine reg_walk H hAr hAE X5.kept hS hp wE p5 (fun p hp' ↦ ?_) (fun w hw ↦ ?_) rfl rfl (fun p hp' ↦ ?_) rfl ⟨trivial, trivial⟩ q5 ⟨fun t6 hl6 q6 ↦ ?_, trivial⟩
  · simp only [atE, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · refine X5.kept.rsp.trans ((hAE.eval_ptr (k := k) 0).trans ?_).symm
      simp [slot]
    · exact (kr .rcx (by simp)).trans (ecx.trans (BitVec.add_zero _).symm)
  · rcases List.mem_append.mp hw with hw | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨rfl, .inl ⟨rfl, by decide, ?_⟩⟩
        rw [show (NativeRustcX64.Sym.ptr 2 0).eval (atE.envAt k gE t5.data) = a.config from BitVec.add_zero _]
        exact x5 (by simp [setupWords]) (by decide) (by decide)
      · exact ⟨rfl, .inl ⟨rfl, by decide, x5 (o := 7824) (v := a.ps.toNat) (by simp [setupWords]) (by decide) (by decide)⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (x5 (by simp [setupWords]) (by decide) (by decide))⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (x5 (by simp [setupWords]) (by decide) (by decide))⟩⟩
      · exact ⟨rfl, .inr (wc5 (o := 48) (by show 48 + 8 ≤ 64; decide) (ProverAsm.Bus.X64.wordAt_of_usizeAt hq1))⟩
      · exact ⟨rfl, .inr (word_nat (wc5 (o := 56) (by show 56 + 8 ≤ 64; decide) (ProverAsm.Bus.X64.wordAt_of_usizeAt hq2)))⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have hj := List.mem_range.mp hj
      refine ⟨rfl, .inr ?_⟩
      rw [show (NativeRustcX64.Sym.var (31 + j)).eval (atE.envAt k gE t5.data) = _ from hgE j hj]
      exact hD X5.kept j hj
  · obtain rfl := List.mem_singleton.mp hp'
    exact v63_ok z5 _
  have E6 := (Mid.start X5.kept).leaf H hAr hS hAE hl6 (f' := recFrame) (o := 8) rfl (by omega) (lim := limE) (by decide +kernel) (by decide)
  have fe : ∀ {o n : Nat} {v : NativeRustcX64.Sym}, hasWord atE wE.S0 0 (o + 8) v = true → v.eval (atE.envAt k gE t5.data) = BitVec.ofNat 64 n → n < 2 ^ 64 → FrWord m0 o n t6.data := fun h1 h2 h3 ↦ by
    have h4 := ro_fr hAE hl6 h1
    rw [h2, nat64 h3] at h4
    exact h4
  have hwE : ([(816, 9), (896, 11), (824, 12), (904, 14), (208, 15)].all fun x ↦ Nat.blt x.2 20 && hasWord atE wE.S0 0 (x.1 + 8) (.var (31 + x.2))) = true := by decide +kernel
  have d6 : ∀ x ∈ [(816, 9), (896, 11), (824, 12), (904, 14), (208, 15)], FrWord m0 x.1 (wordOf m0.dmem (off a.data (8 * (x.2 + 1))) 8) t6.data := fun x hx ↦ by
    have h1 := List.all_eq_true.mp hwE x hx
    rw [Bool.and_eq_true, Nat.blt_eq] at h1
    have h2 := ro_fr hAE hl6 h1.2
    rw [show (NativeRustcX64.Sym.var (31 + x.2)).eval (atE.envAt k gE t5.data) = _ from hgE _ h1.1, hdv] at h2
    exact h2
  have N6 := N5.trans_keep E6
  have X6 := M1.trans_keep N6
  have c1 : ∀ {o v : Nat}, FrWord m0 o v t1.data → clear ((frOf [] ++ [(2976, 2976 + 32)] ++ [(3072, 3072 + 32)] ++ [(3040, 3040 + 32)]) ++ frOf limE) o = true → o + 8 ≤ frN → FrWord m0 o v t6.data := fun h hc ho ↦ N6.word h hc ho
  have c0 : ∀ {o v : Nat}, FrWord m0 o v st.data → clear (frOf limS ++ ((frOf [] ++ [(2976, 2976 + 32)] ++ [(3072, 3072 + 32)] ++ [(3040, 3040 + 32)]) ++ frOf limE)) o = true → o + 8 ≤ frN → FrWord m0 o v t6.data := fun h hc ho ↦ X6.word h hc ho
  have a8 : reg t5.data .r8 = _ := (kr .r8 (by simp)).trans e8
  have a9 : reg t5.data .r9 = _ := (kr .r9 (by simp)).trans e9
  have a14 : reg t5.data .r14 = _ := (kr .r14 (by simp)).trans e14
  have a15 : reg t5.data .r15 = _ := (kr .r15 (by simp)).trans e15
  have adi : reg t5.data .rdi = _ := (kr .rdi (by simp)).trans edi
  have adx : reg t5.data .rdx = _ := (kr .rdx (by simp)).trans edx
  have hrow : 2 ^ rowsLog a < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hlg
  have g832 : FrWord m0 832 (64 - a.nLanes) t6.data := fe (v := .reg .rdi) (by decide +kernel) adi (by omega)
  have g920 : FrWord m0 920 (a.nLanes + 1) t6.data := fe (v := .bin .add .W64 (.reg .r14) (.lit 1)) (by decide +kernel) (by show BinOp.apply .add .W64 (reg t5.data .r14) _ = _; rw [a14]; exact v3) (by omega)
  have g2016 : FrWord m0 2016 (8 * 64) t6.data := fe (v := .bin .mul .W64 (.reg .r15) (.lit 8)) (by decide +kernel) (by show BinOp.apply .mul .W64 (reg t5.data .r15) _ = _; rw [a15]; rfl) (by decide)
  have g2592 : FrWord m0 2592 (a.nLanes / 16 * 16) t6.data := fe (v := .reg .r8) (by decide +kernel) a8 (by omega)
  have g2600 : FrWord m0 2600 (a.nLanes / 4 * 4) t6.data := fe (v := .reg .r9) (by decide +kernel) a9 (by omega)
  have g2024 : FrWord m0 2024 (8 * (a.nLanes / 16 * 16)) t6.data := fe (v := .bin .mul .W64 (.reg .r8) (.lit 8)) (by decide +kernel) (by show BinOp.apply .mul .W64 (reg t5.data .r8) _ = _; rw [a8]; exact v5) (by omega)
  have g2032 : FrWord m0 2032 (8 * (a.nLanes / 4 * 4)) t6.data := fe (v := .bin .mul .W64 (.reg .r9) (.lit 8)) (by decide +kernel) (by show BinOp.apply .mul .W64 (reg t5.data .r9) _ = _; rw [a9]; exact v6) (by omega)
  have g2624 : FrWord m0 2624 (wordOfInt (64 - a.nLanes - 1)) t6.data := fe (v := .bin .add .W64 (.reg .rdi) (.lit 18446744073709551615)) (by decide +kernel) (by show BinOp.apply .add .W64 (reg t5.data .rdi) _ = _; rw [adi]; exact v4) (i64 _)
  have g2040 : FrWord m0 2040 a.levels.length t6.data := fe (v := .var 29) (by decide +kernel) rfl (by omega)
  have eL1 : (NativeRustcX64.Sym.bin .add .W64 (.var 23) (.lit 18446744073709551615)).eval (atE.envAt k gE t5.data) = BitVec.ofNat 64 (a.levels.length - 1) := (lane_nums2 _ (by omega) hL1).2.2.2.2.2.2.2.1
  have g2048 : FrWord m0 2048 (a.levels.length - 1) t6.data := fe (by decide +kernel) eL1 (by omega)
  have g2056 : FrWord m0 2056 (2 ^ rowsLog a) t6.data := fe (v := .reg .rdx) (by decide +kernel) adx hrow
  have g280 : FrWord m0 280 (off a.ps 8).toNat t6.data := ro_fr hAE hl6 (v := .bin .add .W64 (.var 22) (.lit 8)) (by decide +kernel)
  have g2616 : FrWord m0 2616 a.configBufs.queries.toNat t6.data := ro_fr hAE hl6 (v := .var 28) (by decide +kernel)
  have g184 : FrWord m0 184 (2 ^ s.mu) t6.data := fe (v := .var 24) (by decide +kernel) rfl (by omega)
  have g48 : FrWord m0 48 0 t6.data := fe (v := .lit 0) (by decide +kernel) rfl (by decide)
  have hw63 : ((List.range 4).all fun i ↦ hasWord atE wE.S0 0 (3008 + 8 * i + 8) (.lit 63)) = true := by decide +kernel
  have z63 : ∀ i < 4, FrWord m0 (3008 + 8 * i) 63 t6.data := fun i hi ↦ fe (v := .lit 63) (List.all_eq_true.mp hw63 i (List.mem_range.mpr hi)) rfl (by decide)
  have z4' : ∀ i < 4, FrWord m0 (2976 + 8 * i) 4 t6.data := fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact E6.word (M5.word (M4.word (c3 _ hi) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
  have z8' : ∀ i < 4, FrWord m0 (3072 + 8 * i) 8 t6.data := fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact E6.word (M5.word (c4 _ hi) (by decide) (by decide)) (by decide) (by decide)
  have z12 : ∀ i < 4, FrWord m0 (3040 + 8 * i) 12 t6.data := fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> exact E6.word (c5 _ hi) (by decide) (by decide)
  have hsp : ∀ o, off (rspOf t6.data) o = fr m0 o := fun o ↦ by rw [X6.kept.rsp]; rfl
  have hfix : RecFixed a m0 t6.data := by
    refine ⟨X6.kept.rsp, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [hsp]
      rcases List.mem_append.mp hw with hw | hw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [c0 (lw (by simp [setupWords])) rfl (Nat.le_of_ble_eq_true rfl), c0 (lw (by simp [setupWords])) rfl (Nat.le_of_ble_eq_true rfl), c1 b672 rfl (Nat.le_of_ble_eq_true rfl), c1 b680 rfl (Nat.le_of_ble_eq_true rfl), c1 b728 rfl (Nat.le_of_ble_eq_true rfl),
          c0 (lw (by simp [setupWords])) rfl (Nat.le_of_ble_eq_true rfl), g832, g920, c0 (lw (by simp [setupWords])) rfl (Nat.le_of_ble_eq_true rfl), g2016, g2024, g2032, g2040, g2048, g2056, c1 b2584 rfl (Nat.le_of_ble_eq_true rfl), g2592, g2600,
          c1 b2608 rfl (Nat.le_of_ble_eq_true rfl), g2624, c1 b2632 rfl (Nat.le_of_ble_eq_true rfl), c1 b2640 rfl (Nat.le_of_ble_eq_true rfl), g280, c0 (lw (by simp [setupWords])) rfl (Nat.le_of_ble_eq_true rfl), c0 (lw (by simp [setupWords])) rfl (Nat.le_of_ble_eq_true rfl),
          g2616, c0 (lw (by simp [setupWords])) rfl (Nat.le_of_ble_eq_true rfl), c0 (lw (by simp [setupWords])) rfl (Nat.le_of_ble_eq_true rfl)]
      · obtain ⟨i, hi, hw⟩ := List.mem_flatMap.mp hw
        have hi := List.mem_range.mp hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        exacts [z4' i hi, z63 i hi, z12 i hi, z8' i hi]
    · rw [hsp]
      have hx : ∀ w ∈ recWitnessWords, (∃ x ∈ [(2928, 0), (2936, 1), (2944, 2), (2952, 3), (2960, 4), (592, 5), (808, 6), (2912, 7), (2920, 8), (912, 8), (2896, 10), (2904, 11), (2880, 13), (2888, 14), (3104, 16), (3112, 17), (3120, 18), (3128, 19)],
          w = (x.1, 8 * (x.2 + 1)) ∧ clear ((frOf [] ++ [(2976, 2976 + 32)] ++ [(3072, 3072 + 32)] ++ [(3040, 3040 + 32)]) ++ frOf limE) x.1 = true ∧ x.1 + 8 ≤ 7832) ∨
          ∃ x ∈ [(816, 9), (896, 11), (824, 12), (904, 14), (208, 15)], w = (x.1, 8 * (x.2 + 1)) := by decide
      rcases hx w hw with ⟨x, h1, rfl, h2, h3⟩ | ⟨x, h1, rfl⟩
      · exact c1 (d1 x h1) h2 h3
      · exact d6 x h1
  refine .done _ ⟨hl6.2.2, first_of hE hmu hps h hk X6 (by decide) (by decide) hfix g184 g48 (c1 b496 (by decide) (by decide)) (c1 b504 (by decide) (by decide)) (c1 b512 (by decide) (by decide)) (c1 b1680 (by decide) (by decide)) ?_ ?_ ?_ ?_, q6⟩
  · exact (congrArg BitVec.toNat (hl6.1.regs .r15 (.var 24) rfl)).trans (nat64 (by omega))
  · exact (congrArg BitVec.toNat (hl6.1.regs .r9 (.lit 0) rfl)).trans rfl
  · rw [show reg t6.data .rdx = BitVec.ofNat 64 (2 ^ rowsLog a) from (hl6.1.regs .rdx (.reg .rdx) rfl).trans adx, nat64 hrow]; exact g2056
  · have e := hl6.1.regs .rcx _ rfl
    rw [show reg t6.data .rcx = BitVec.ofNat 64 (a.levels.length - 1) from e.trans eL1, nat64 (by omega)]; exact g2048

end

end

#guard_axioms const_step
#guard_axioms setup_first

end ProverAsm.Whir.Rec.Zero
