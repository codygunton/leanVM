module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.PadSum
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SlotSum
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Model.KeccakGkr.Layer.Basic
import ProverAsm.Heavy

/-!
# The groups of a pass that are padding alone (x86-64)

- `FoldT`: what the code after the tasks' sums has of the state before it;
- `PadM`, `PadR`: the state between two segments;
- `PadM.turn`, `PadM.loop`: a segment's padding groups, all of them;
- `PassedCut`: the state after them, at `7538`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Layer (TailState RoundData Rows)
open ProverAsm.Model.KeccakGkr.Callees
open ToRound
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (WordsAt AddSpec roundAddLabel addFrame)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open Row (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- **What the code after the pass's sums has of the state before it.** -/
structure FoldU [Kraken.Labels] (a : LayerArgs) (i : Nat) (m0 : MachineData) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (pw eb : BitVec 64) (m : MachineData) : Prop where
  held : RdHeld a m0 P h (nextSt x ch) (tw.bound ++ [ch]) tw padsW m
  idx : FW m0 m 736 (i + 1)
  vec : FW m0 m 1528 (2 ^ (tw.bound.length + 1)) ∧ FW m0 m 1536 pw.toNat
  task : FW m0 m 1456 (min (nextL tw.layout (tw.bound ++ [ch])).m 4)
  eq : FW m0 m 1008 (2 ^ (taskPt a i tw ch).length) ∧ FW m0 m 1016 eb.toNat
  rows : RowsAt m.dmem (half a (!h)).1 (newRows x ch tw padsW) (nextL tw.layout (tw.bound ++ [ch])).len
  live : (nextL tw.layout (tw.bound ++ [ch])).live ≤ (nextL tw.layout (tw.bound ++ [ch])).m
  room : 4800 * ((nextL tw.layout (tw.bound ++ [ch])).m * (nextL tw.layout (tw.bound ++ [ch])).segments) ≤ (half a (!h)).2

/-- The frame's ranges that it speaks of. -/
abbrev fuR : List (Nat × Nat) := heldR ++ [(736, 744), (1528, 1544), (1456, 1464), (1008, 1024)]

/-- **What the code after the tasks' sums has of the state before it**: the next coordinate's number and place too. -/
structure FoldT [Kraken.Labels] (a : LayerArgs) (i : Nat) (m0 : MachineData) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (pw eb : BitVec 64) (m : MachineData) : Prop
    extends FoldU a i m0 P h x ch tw padsW pw eb m where
  next : FW m0 m 384 (i + 2)
  point : i + 2 ≤ a.claim.point.length → FW m0 m 256 (a.pb.1 + BitVec.ofNat 64 (24 * (i + 2))).toNat

/-- The frame's ranges that it speaks of. -/
abbrev ftR : List (Nat × Nat) := fuR ++ [(384, 392), (256, 264)]

/-- The sums of the pass, of the model. -/
def passS (a : LayerArgs) (i : Nat) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) : SumsW :=
  passSumsW (basisAt x.s) x.s (roundData a x.s) (nextL tw.layout (tw.bound ++ [ch])) padsW (a.claim.point.drop (i + 2)) (foldWriteW (basisAt x.s) x.s tw.src tw.layout padsW (tw.bound ++ [ch]))

/-- **The pass's sums are ready** (`7538`), at `2432`. Conditions not shown together. -/
structure PassedCut [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (pw eb : BitVec 64) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ 16 m
  keep : FoldT a i m0 P h x ch tw padsW pw eb m
  sums : SumsF m0 m.dmem 2432 (passS a i x ch tw padsW)

/-- The groups of a segment. -/
abbrev grpN (tw : TailStateW) (ch : E) : Nat := (nextL tw.layout (tw.bound ++ [ch])).m / min (nextL tw.layout (tw.bound ++ [ch])).m 4

/-- **Between two segments**: the padding groups of the first `j` are added. Conditions not shown together. -/
structure PadM [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (pw eb : BitVec 64) (j : Nat) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ 16 m
  keep : FoldT a i m0 P h x ch tw padsW pw eb m
  eqs : ∀ b < 2 ^ (taskPt a i tw ch).length, ElemAt m.dmem (eb + BitVec.ofNat 64 (24 * b)) ((passEq (nextL tw.layout (tw.bound ++ [ch])) (a.claim.point.drop (i + 2))).getD b 0)
  sums : SumsF m0 m.dmem 2432 (padSums (basisAt x.s) x.s (roundData a x.s) (nextL tw.layout (tw.bound ++ [ch])) padsW (a.claim.point.drop (i + 2)) j (foldSums a i x ch tw padsW))
  grp : FW m0 m 352 (grpN tw ch)
  wts : FW m0 m 96 (eb + BitVec.ofNat 64 (24 * taskN tw ch)).toNat ∧ FW m0 m 192 (24 * (grpN tw ch - taskN tw ch))

/-- The registers at a segment's head but RSI. -/
structure PadR (tw : TailStateW) (ch : E) (j : Nat) (m : MachineData) : Prop where
  rbx : reg m .rbx = BitVec.ofNat 64 j
  r12 : reg m .r12 = BitVec.ofNat 64 (8 * ((grpN tw ch - taskN tw ch) / 8))
  r13 : reg m .r13 = BitVec.ofNat 64 (grpN tw ch - taskN tw ch)
  r15 : reg m .r15 = BitVec.ofNat 64 (nextL tw.layout (tw.bound ++ [ch])).segments

/-- **After the division** (`7369`, `7403`): the numbers of segments, of the padding groups, of groups and of tasks in registers. Conditions not shown together. -/
structure PadQ [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (pw eb : BitVec 64) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ 16 m
  keep : FoldT a i m0 P h x ch tw padsW pw eb m
  eqs : ∀ b < 2 ^ (taskPt a i tw ch).length, ElemAt m.dmem (eb + BitVec.ofNat 64 (24 * b)) ((passEq (nextL tw.layout (tw.bound ++ [ch])) (a.claim.point.drop (i + 2))).getD b 0)
  sums : SumsF m0 m.dmem 2432 (foldSums a i x ch tw padsW)
  grp : FW m0 m 352 (grpN tw ch)
  rax : reg m .rax = BitVec.ofNat 64 (nextL tw.layout (tw.bound ++ [ch])).segments
  rcx : reg m .rcx = BitVec.ofNat 64 (grpN tw ch - taskN tw ch)
  rsi : reg m .rsi = BitVec.ofNat 64 (grpN tw ch)
  rdi : reg m .rdi = BitVec.ofNat 64 (taskN tw ch)

/-- The frame's ranges that `PadM` speaks of but the sums'. -/
abbrev pmR : List (Nat × Nat) := ftR ++ [(352, 360), (96, 104), (192, 200)]

end

public section

/-- **The weights' number.** -/
theorem groups_eq {a : LayerArgs} {i : Nat} {x : LayerState} {ch : E} {base : PackState} {tw : TailStateW} {ts : TailState} {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row}
    (hc : RdCore a i x base tw ts padsW pads) (hi : i < a.claim.point.length) : grpN tw ch * (nextL tw.layout (tw.bound ++ [ch])).segments = 2 ^ (taskPt a i tw ch).length := by
  refine Nat.le_antisymm (groups_le hc hi) ?_
  have hL := hc.foldLay hi ch
  have ht := hL.total
  obtain ⟨b, hb⟩ := hL.pow
  have h3 := (tasks_le (Nat.le_refl _) hL.pow).2.2
  unfold taskPt grpN at *
  set D := nextL tw.layout (tw.bound ++ [ch]) with hD
  by_cases h4 : 4 ≤ D.m
  · rw [Nat.min_eq_right h4] at h3 ⊢
    rw [ite_eq_left rfl, List.length_drop, List.length_drop]
    have h5 : 2 ^ (a.claim.point.length - (i + 1)) ≥ 4 * 2 ^ (a.claim.point.length - (i + 2) - 1) ∨ a.claim.point.length - (i + 1) ≤ 1 := by
      by_cases hk : 2 ≤ a.claim.point.length - (i + 1)
      · left; rw [show a.claim.point.length - (i + 1) = a.claim.point.length - (i + 2) - 1 + 2 by omega, Nat.pow_add]; omega
      · right; omega
    have h6 : D.m / 4 * D.segments * 4 = D.m * D.segments := by rw [Nat.mul_right_comm, h3]
    have h7 : 1 ≤ D.segments := by rcases hL.segs with h | h <;> omega
    have h8 := Nat.mul_le_mul h4 h7
    rcases h5 with h5 | h5
    · omega
    · have : 2 ^ (a.claim.point.length - (i + 1)) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) h5
      omega
  · have hm : 0 < D.m := by rw [hb]; exact Nat.two_pow_pos b
    have hb2 : D.m ≤ 2 := by
      by_contra hc2
      have : 2 ≤ b := by by_contra hb'; have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show b ≤ 1 by omega); omega
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) this
      omega
    rw [Nat.min_eq_left (by omega), ite_eq_right (by omega), Nat.div_self hm, Nat.one_mul, List.length_drop]
    rcases Nat.eq_zero_or_pos (a.claim.point.length - (i + 1)) with h0 | h0
    · rw [show a.claim.point.length - (i + 2) = 0 by omega]
      rcases hL.segs with h | h <;> omega
    · have h9 : 2 ^ (a.claim.point.length - (i + 1)) = 2 * 2 ^ (a.claim.point.length - (i + 2)) := by
        rw [show a.claim.point.length - (i + 1) = a.claim.point.length - (i + 2) + 1 by omega, Nat.pow_succ]; omega
      have := Nat.mul_le_mul_right D.segments hb2
      omega

/-! ## Numbers -/

theorem shr3 {n : Nat} (hn : 24 * n < 2 ^ 64) : BinOp.apply .shr .W64 (BitVec.ofNat 64 (24 * n)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (3 * n) := by
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq, show NativeRustcX64.Sym.shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 (24 * n)) >>> 3).toNat = _
  rw [BitVec.toNat_ushiftRight, nat64 hn, Nat.shiftRight_eq_div_pow, nat64 (by omega)]
  omega

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := rfl
theorem and64 (x y : BitVec 64) : BinOp.apply .and .W64 x y = x &&& y := rfl

/-- The code divides by three with the inverse of three. -/
theorem div3 {n : Nat} (_ : 24 * n < 2 ^ 64) : BitVec.ofNat 64 (3 * n) * BitVec.ofNat 64 12297829382473034411 = BitVec.ofNat 64 n := by
  rw [← BitVec.ofNat_mul]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem and_eights {n : Nat} (hn : n < 2 ^ 60) : BitVec.ofNat 64 1152921504606846968 &&& BitVec.ofNat 64 n = BitVec.ofNat 64 (8 * (n / 8)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, nat64 (by omega), nat64 (by omega), nat64 (by omega)]
  have e1 : (1152921504606846968 : Nat) = (2 ^ 57 - 1) <<< 3 := by decide
  have e2 : 8 * (n / 8) = (n >>> 3) <<< 3 := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  have h3 : n >>> 3 < 2 ^ 57 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases h : 3 ≤ i
  · rw [show 3 + (i - 3) = i by omega]
    by_cases h' : i - 3 < 57
    · simp [h, h']
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [h]

/-- **The numbers that the loop's registers get**: of the segments, and of a segment's padding groups with their bytes. -/
theorem gb_eval [Kraken.Labels] {env : Env} {g : Bool} {sg n : Nat} (hsg : sg = 1 ∨ sg = 2) (hn : 24 * n < 2 ^ 64) (hax : env.regs .rax = BitVec.ofNat 64 sg) (hcx : env.regs .rcx = BitVec.ofNat 64 n) (h8 : (fL 1408).eval env = BitVec.ofNat 64 2) :
    (sgS g).eval env = BitVec.ofNat 64 sg ∧ byS.eval env = BitVec.ofNat 64 (24 * n) ∧ nuS.eval env = BitVec.ofNat 64 n ∧ (Sym.bin .and .W64 (.lit 1152921504606846968) nuS).eval env = BitVec.ofNat 64 (8 * (n / 8)) := by
  have hqs : (if g then Sym.un .trunc .W32 (.reg .rax) else .reg .rax).eval env = BitVec.ofNat 64 sg := by
    cases g
    · exact hax
    · show UnOp.trunc.apply .W32 (env.regs .rax) = _
      rw [hax]; exact trunc32 (by omega)
  have hby : byS.eval env = BitVec.ofNat 64 (24 * n) := by
    show BinOp.apply .shl .W64 (env.regs .rcx) (BitVec.ofNat 64 3) + BinOp.apply .shl .W64 (env.regs .rcx) (BitVec.ofNat 64 3) * BitVec.ofNat 64 2 = _
    rw [hcx, shl3, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1; omega
  have hnu : nuS.eval env = BitVec.ofNat 64 n := by
    have e : nuS.eval env = BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (byS.eval env) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 12297829382473034411) := by simp only [Sym.eval]
    rw [e, mul64, hby, shr3 hn, div3 hn]
  refine ⟨?_, hby, hnu, ?_⟩
  · show (if (!decide ((if g then Sym.un .trunc .W32 (.reg .rax) else .reg .rax).eval env < (fL 1408).eval env)) = true then (fL 1408).eval env else (if g then Sym.un .trunc .W32 (.reg .rax) else .reg .rax).eval env) = _
    rw [hqs, h8, decNatLt (by omega) (by omega)]
    rcases hsg with e | e <;> rw [e] <;> rfl
  · have e : (Sym.bin .and .W64 (.lit 1152921504606846968) nuS).eval env = BinOp.apply .and .W64 (BitVec.ofNat 64 1152921504606846968) (nuS.eval env) := by simp only [Sym.eval]
    rw [e, and64, hnu, and_eights (by omega)]

section
variable [Host] {k S Si : Nat} {rt : Runtime} {a : LayerArgs} {i : Nat} {m0 m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {base : PackState} {tw : TailStateW} {ts : TailState}
  {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {pw eb : BitVec 64} {j : Nat} {st : MachineState}

/-- The new rows are in the scratch's first block. -/
theorem FoldU.row_in (H : FoldU a i m0 P h x ch tw padsW pw eb m) {u : Nat} (hu : u < 38400 * (nextL tw.layout (tw.bound ++ [ch])).len) : InRange a.table.1 (8 * a.table.2) ((half a (!h)).1 + BitVec.ofNat 64 u) := by
  refine half_in H.held.sizes.1 (!h) (inRange_of_lt _ (Nat.lt_of_lt_of_le hu ?_))
  have := Nat.mul_le_mul_left (nextL tw.layout (tw.bound ++ [ch])).segments H.live
  have h2 := H.room
  show 38400 * ((nextL tw.layout (tw.bound ++ [ch])).segments * (nextL tw.layout (tw.bound ++ [ch])).live) ≤ _
  rw [Nat.mul_comm _ (nextL tw.layout (tw.bound ++ [ch])).m] at this
  omega

theorem FoldU.eff (H : FoldU a i m0 P h x ch tw padsW pw eb m) {W : List (Nat × Nat)} (E : Eff (a.call rt S m0) (allK a P) W m.dmem m'.dmem) (hW : offR fuR W = true) : FoldU a i m0 P h x ch tw padsW pw eb m' := by
  have hd : Same (FrB m0 fuR) m.dmem m'.dmem := E.fr hW
  have t : ∀ {o v : Nat}, inR fuR o 8 = true → FW m0 m o v → FW m0 m' o v := fun h1 h2 ↦ fwSame hd h1 h2
  refine ⟨H.held.eff E (List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_left _ hab)), t (by decide) H.idx, ⟨t (by decide) H.vec.1, t (by decide) H.vec.2⟩,
    t (by decide) H.task, ⟨t (by decide) H.eq.1, t (by decide) H.eq.2⟩, rowsSame (E.blk (b := (a.table.1, 8 * a.table.2)) (by simp [allK])) H.rows fun _ hu ↦ H.row_in hu, H.live, H.room⟩

theorem FoldT.eff (H : FoldT a i m0 P h x ch tw padsW pw eb m) {W : List (Nat × Nat)} (E : Eff (a.call rt S m0) (allK a P) W m.dmem m'.dmem) (hW : offR ftR W = true) : FoldT a i m0 P h x ch tw padsW pw eb m' := by
  have hd : Same (FrB m0 ftR) m.dmem m'.dmem := E.fr hW
  exact ⟨H.toFoldU.eff E (List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_left _ hab)), fwSame hd (by decide) H.next, fun hi ↦ fwSame hd (by decide) (H.point hi)⟩

theorem foldK_allK {W : List (Nat × Nat)} {d d' : DataMem} (E : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) W d d') : Eff (a.call rt S m0) (allK a P) W d d' := E.mono (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) (by
  refine List.all_eq_true.mpr fun ab hab ↦ List.any_eq_true.mpr ⟨ab, hab, ?_⟩
  simp)

/-- A stretch keeps the facts that writes none of their words; the sums are given. -/
theorem PadM.set (H : PadM rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb j m) {W : List (Nat × Nat)} {j' : Nat} (E : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) W m.dmem m'.dmem) (hW : offR pmR W = true)
    (hB : Base (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ 16 m')
    (hs : SumsF m0 m'.dmem 2432 (padSums (basisAt x.s) x.s (roundData a x.s) (nextL tw.layout (tw.bound ++ [ch])) padsW (a.claim.point.drop (i + 2)) j' (foldSums a i x ch tw padsW))) : PadM rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb j' m' := by
  have hd : Same (FrB m0 pmR) m.dmem m'.dmem := E.fr hW
  refine ⟨hB, H.keep.eff (foldK_allK E) (List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_left _ hab)),
    fun q hq ↦ elemSame (E.blk (b := (eb, 24 * 2 ^ (taskPt a i tw ch).length)) (List.mem_cons_self ..)) (H.eqs q hq) fun u hu ↦ ?_, hs, fwSame hd (by decide) H.grp, fwSame hd (by decide) H.wts.1, fwSame hd (by decide) H.wts.2⟩
  rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (show _ < 24 * 2 ^ (taskPt a i tw ch).length by omega)

theorem PadM.eff (H : PadM rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb j m) {W : List (Nat × Nat)} (E : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) W m.dmem m'.dmem) (hW : offR (pmR ++ [(2432, 3008)]) W = true)
    (hB : Base (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ 16 m') : PadM rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb j m' :=
  H.set E (List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_left _ hab)) hB (SumsF.keep (c := a.call rt S m0) H.sums E (List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_right pmR hab)))

omit [Host] in
theorem padSums_zero {tb : ℕ → ℕ → ProverAsm.Model.KeccakGkr.Clmul.Limbs} {s : E} {rd : RoundData} {dst : Rows} {pads : Array WRow} {pt : List E} {sums : SumsW} : padSums tb s rd dst pads pt 0 sums = sums := by
  unfold padSums
  rw [List.range_zero, List.foldl_nil]

omit [Host] in
/-- The padding groups of one segment more. -/
theorem padSums_succ {tb : ℕ → ℕ → ProverAsm.Model.KeccakGkr.Clmul.Limbs} {s : E} {rd : RoundData} {dst : Rows} {pads : Array WRow} {pt : List E} {n : ℕ} {sums : SumsW} :
    padSums tb s rd dst pads pt (n + 1) sums = addQuadW tb s rd (padSums tb s rd dst pads pt n sums) (fun _ ↦ pads.getD n zeroRow) (padEq dst pt n) := by
  unfold padSums
  rw [List.range_succ, List.foldl_append]
  rfl

/-- **The head of a segment**, towards the eights or towards the ones: its four slices are written. -/
theorem PadM.turn (hadd : AddSpec rt Si) (hSi : Fits (a.call rt S m0) (Si + addFrame)) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hG : grpN tw ch * (nextL tw.layout (tw.bound ++ [ch])).segments = 2 ^ (taskPt a i tw ch).length)
    (hT : taskN tw ch < grpN tw ch) (hsg : (nextL tw.layout (tw.bound ++ [ch])).segments ≤ 2) (hj : j < (nextL tw.layout (tw.bound ++ [ch])).segments) (H : PadM rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb j st.data) (R : PadR tw ch j st.data)
    (rsi : reg st.data .rsi = BitVec.ofNat 64 (grpN tw ch)) (hpc : st.pc = Host.addrOf (k + 7425)) :
    Eventually (step1 Host.exe) (fun st' ↦ PadM rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb (j + 1) st'.data ∧
      (j + 1 < (nextL tw.layout (tw.bound ++ [ch])).segments ∧ st'.pc = Host.addrOf (k + 7425) ∧ PadR tw ch (j + 1) st'.data ∧ reg st'.data .rsi = BitVec.ofNat 64 (grpN tw ch) ∨
        j + 1 = (nextL tw.layout (tw.bound ++ [ch])).segments ∧ st'.pc = Host.addrOf (k + 7538))) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hKb : ∀ b ∈ foldK a i P ch tw pw eb, KeptB (a.call rt S m0) (foldBl a i P ch tw pw eb) b := foldK_kept fun _ h ↦ h
  set G := grpN tw ch with hGd
  set Ta := taskN tw ch with hTd
  set D := nextL tw.layout (tw.bound ++ [ch]) with hDd
  have hN : 24 * 2 ^ (taskPt a i tw ch).length ≤ 2 ^ 64 := by
    have h1 : eb.toNat + 24 * 2 ^ (taskPt a i tw ch).length ≤ 2 ^ 64 := KeptB.ok he H.pt.run (b := (eb, 24 * 2 ^ (taskPt a i tw ch).length)) (.inl (List.mem_cons_self ..))
    omega
  have hGj : G * j + G ≤ 2 ^ (taskPt a i tw ch).length := by
    rw [← hG]; have := Nat.mul_le_mul_left G (Nat.succ_le_of_lt hj); rwa [Nat.mul_succ] at this
  have hn0 : 0 < G - Ta := by omega
  have hn60 : G - Ta < 2 ^ 60 := by omega
  have hle : 24 * (G * j + Ta) + 24 * (G - Ta) ≤ 24 * 2 ^ (taskPt a i tw ch).length := by omega
  have ehp : ∀ {o v : Nat} {j' : Nat}, FW m0 st.data o v → (fL o).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + j')).toBitVec) = BitVec.ofNat 64 v := fun h ↦ fl_eval (c := a.call rt S m0) h
  have ehp64 : ∀ {o : Nat} {v : BitVec 64} {j' : Nat}, FW m0 st.data o v.toNat → (fL o).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + j')).toBitVec) = v := fun h ↦ fl_eval64 (c := a.call rt S m0) h
  -- The head.
  refine H.pt.walkS hp he hpc 0 (fx := []) (w := []) (r := []) gcRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s1 W1 p1 L1 ↦ ?_
  have head : ∃ g, T = toGC g := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hTm
    exact hTm.elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨g, rfl⟩ := head
  have E1 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) [(0, 16), (11472, 11536)] st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hKb fun _ h ↦ no h
  have M1 := H.eff E1 (by decide) p1
  have c1 : (!decide (24 * (G - Ta) < 192)) = g := by
    have := W1.conds (.not (.cmp .ult .W64 (fL 192) (.lit 192)), g) (by simp [toGC])
    have : (!decide ((fL 192).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) < BitVec.ofNat 64 192)) = g := this
    rw [ehp H.wts.2, decNatLt (by omega) (by decide)] at this
    exact this
  have hp1 : pdR.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = a.pads.1 + BitVec.ofNat 64 (38400 * j) := by
    show (fL 64).eval _ + reg st.data .rbx * BitVec.ofNat 64 38400 = _
    rw [ehp64 H.keep.held.table.padWords.1, R.rbx, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hax : reg s1.data .rax = eb + BitVec.ofNat 64 (24 * (G * j + Ta)) := by
    refine (W1.regs (.rax, wtA) (by simp [toGC])).trans ?_
    show (fL 96).eval _ + (reg st.data .rbx * reg st.data .rsi + reg st.data .rbx * reg st.data .rsi * 2#64) * 8#64 = _
    rw [ehp64 H.wts.1, R.rbx, rsi, ← BitVec.ofNat_mul, Round.tri_toNat, Prove.add_add_ofNat, Nat.mul_comm j]
    congr 2; omega
  have kr1 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], reg s1.data r = reg st.data r := fun r hr ↦ W1.keptS (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
  have rw1 : ∀ q < 4, WordAt s1.data.dmem (lf m0 (11456 + 16 * q)) 8 (a.pads.1 + BitVec.ofNat 64 (38400 * j)).toNat ∧ WordAt s1.data.dmem (lf m0 (11456 + 16 * q + 8)) 8 4800 := fun q hq ↦ by
    have m1 : ∀ w ∈ [(0, 11472 + 16 * q, pdR), (0, 11480 + 16 * q, .lit 4800)], w ∈ (toGC g).words := fun w hw ↦ List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq, hw⟩
    have a1 := W1.wordS (r := 0) (o := 11472 + 16 * q) (v := pdR) (m1 _ (by simp)) rfl hp1
    have a2 := W1.wordS (r := 0) (o := 11480 + 16 * q) (v := .lit 4800) (m1 _ (by simp)) rfl (y := 4800#64) rfl
    exact ⟨fw_of (c := a.call rt S m0) (o := 11456 + 16 * q) (by rw [show 11456 + 16 * q + 16 = 11472 + 16 * q by omega]; exact a1), fw_of (c := a.call rt S m0) (o := 11456 + 16 * q + 8) (by rw [show 11456 + 16 * q + 8 + 16 = 11480 + 16 * q by omega]; exact a2)⟩
  obtain ⟨S1, hm1, hl1⟩ := W1.raw
  have zl : ∀ r ∈ (if g then [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5] else [.mm0]), ∀ q < (if g then 4 else 2), lane64 (s1.data.zmms.get512 r) q = 0#64 := fun r hr q hq ↦ by
    have hl1 : ((if g then [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5] else [.mm0]).all fun r ↦ (List.range (if g then 4 else 2)).all fun j ↦ laneIs S1 r j (· = .lit 0)) = true := hl1
    rw [List.all_eq_true] at hl1
    have := List.all_eq_true.mp (hl1 r hr) q (List.mem_range.mpr hq)
    exact lane_eq hm1 (by cases g <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hq <;> omega) this rfl
  -- The sum of the weights.
  set f : Nat → E := fun e ↦ (passEq D (a.claim.point.drop (i + 2))).getD (G * j + Ta + e) 0 with hf
  have S1' : PdS (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ (foldK a i P ch tw pw eb) (eb, 24 * 2 ^ (taskPt a i tw ch).length) (24 * (G * j + Ta)) (G - Ta) f s1.data s1.data :=
    ⟨p1, .refl, fun e he' ↦ by rw [show 24 * (G * j + Ta) + 24 * e = 24 * (G * j + Ta + e) by omega]; exact M1.eqs _ (by omega), hax, fun _ _ ↦ rfl⟩
  have b0 : (eb, 24 * 2 ^ (taskPt a i tw ch).length) ∈ foldK a i P ch tw pw eb := List.mem_cons_self ..
  have q12 := (kr1 .r12 (by simp)).trans R.r12
  have q13 := (kr1 .r13 (by simp)).trans R.r13
  have sum : Eventually (step1 Host.exe) (fun st' ↦ PdS (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ (foldK a i P ch tw pw eb) (eb, 24 * 2 ^ (taskPt a i tw ch).length) (24 * (G * j + Ta)) (G - Ta) f s1.data st'.data ∧
      st'.pc = Host.addrOf (k + 7524) ∧ InXmm st'.data .mm0 (reg st'.data .rcx) (∑ e ∈ Finset.range (G - Ta), f e)) s1 := by
    cases g with
    | true =>
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1
      refine (S1'.eights hp he hKb b0 hle q12 q13 hn60 _ 0 s1 rfl (by omega) ((W1.regs (.rcx, .lit 0) (by simp [toGC]))) (fun h hh q hq t ht ↦ ?_) W1.stop).bind fun s2 ⟨H2, h2⟩ ↦ ?_
      · rw [Finset.sum_range_zero, zl _ (by interval_cases h <;> interval_cases t <;> simp [vcR]) q hq]
        interval_cases t <;> rfl
      · rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3, h4, h5⟩
        · exact .done _ ⟨H2, h2, h3⟩
        · exact H2.rest hp he hKb b0 hle hn60 q13 h4 h3 h5 h2
    | false => exact S1'.rest hp he hKb b0 hle hn60 q13 hn0 (W1.regs (.rdx, .lit 0) (by simp [toGC])) ⟨zl _ (by simp) 0 (by simp), zl _ (by simp) 1 (by simp), W1.regs (.rcx, .lit 0) (by simp [toGC])⟩ W1.stop
  refine sum.bind fun s2 ⟨H2, g2, a0, a1, a2⟩ ↦ ?_
  have M2 := M1.eff H2.eff (by decide) H2.pt
  -- The call.
  refine H2.pt.walkS hp he g2 7533 (fx := []) (w := []) (r := []) ggRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s3 W3 p3 L3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hTm
  have E3 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) [(0, 16), (49872, 49896)] s2.data.dmem s3.data.dmem := walk_eff he H2.pt.run L3 hKb fun _ h ↦ no h
  have K3 := M2.keep.eff (foldK_allK E3) (by decide)
  have sums3 := SumsF.keep (c := a.call rt S m0) M2.sums E3 (by decide)
  have kr3 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], reg s3.data r = reg st.data r := fun r hr ↦ (W3.keptS (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))).trans ((H2.kr r hr).trans (kr1 r hr))
  have hj2 : j < 2 := by omega
  have hsum : (∑ e ∈ Finset.range (G - Ta), f e) = padEq D (a.claim.point.drop (i + 2)) j := by
    unfold padEq
    rw [ProverAsm.Model.KeccakGkr.Layer.sumRange_eq]
    rfl
  rw [hsum] at a0 a1 a2
  have hel : ElemAt s3.data.dmem (lf m0 49856) (padEq D (a.claim.point.drop (i + 2)) j) := by
    refine ⟨?_, ?_, ?_⟩
    · exact word_kw (fw_of (c := a.call rt S m0) (o := 49856) (W3.wordS (r := 0) (o := 49872) (v := .vreg .mm0 0) (by simp [toGG]) rfl a0))
    · rw [show lf m0 49856 + 8#64 = lf m0 49864 from lf_add m0 49856 8]; exact word_kw (fw_of (c := a.call rt S m0) (o := 49864) (W3.wordS (r := 0) (o := 49880) (v := .vreg .mm0 1) (by simp [toGG]) rfl a1))
    · rw [show lf m0 49856 + 16#64 = lf m0 49872 from lf_add m0 49856 16]; exact word_kw (fw_of (c := a.call rt S m0) (o := 49872) (W3.wordS (r := 0) (o := 49888) (v := .reg .rcx) (by simp [toGG]) rfl a2))
  have S13 : Same (FrB m0 [(11456, 11520)]) s1.data.dmem s3.data.dmem := fun q hq ↦ (E3.fr (R := [(11456, 11520)]) (by decide) q hq).trans (H2.eff.fr (R := [(11456, 11520)]) (by decide) q hq)
  have rw3 : ∀ q < 4, WordAt s3.data.dmem (lf m0 (11456 + 16 * q)) 8 (a.pads.1 + BitVec.ofNat 64 (38400 * j)).toNat ∧ WordAt s3.data.dmem (lf m0 (11456 + 16 * q + 8)) 8 4800 := fun q hq ↦
    ⟨fwSame S13 (by interval_cases q <;> decide) (rw1 q hq).1, fwSame S13 (by interval_cases q <;> decide) (rw1 q hq).2⟩
  have hcl : (a.call rt S m0).l.toNat + 74480 ≤ 2 ^ 64 := he.frameOk.1.frame_nw
  have hsN : NoWrap (lf m0 2432) 576 := by
    have : ((a.call rt S m0).l + BitVec.ofNat 64 2448).toNat = (a.call rt S m0).l.toNat + 2448 := he.frameOk.1.base_add (o := 2448) (by show 2448 < 74480; decide)
    rw [show lf m0 2432 = (a.call rt S m0).l + BitVec.ofNat 64 2448 from lf_eq (a.call rt S m0) 2432]; unfold NoWrap; omega
  have rg : ∀ {q : Reg64} {o : Nat}, (q, Sym.ptr 0 (.ofNat (o + 16))) ∈ toGG.regs → reg s3.data q = lf m0 o := fun {q o} hq ↦ (W3.regs _ hq).trans ((ev_ptr0 (c := a.call rt S m0) (o + 16)).trans (lf_eq (a.call rt S m0) o).symm)
  have hrow := K3.held.table.padRows j hj2
  have hD := K3.held.addData he p3.run (u := 2432) (r := 11456) (e := 49856) hrow rw3 hel ⟨hsN, fun n hn ↦ by rw [lf_add]; exact sums3 n hn⟩ (rg (o := 1136) (by simp [toGG])) (rg (o := 2432) (by simp [toGG])) (rg (o := 11456) (by simp [toGG])) (rg (o := 49856) (by simp [toGG]))
  have A3 : AtCall k (a.call rt S m0) lines _ sp pf pv σ roundAddLabel 7533 s3 := ⟨p3, W3.stop.1, W3.stop.2⟩
  refine p3.run.add hadd hSi he p3.rsp p3.df A3.pc hD (os := 2448) (lf_eq (a.call rt S m0) 2432) (by decide) (zAddReads he p3.run (fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) hrow (by decide)
    ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun q hq ↦ sub_in (b := (a.pads.1, 8 * a.pads.2)) (show _ + 38400 ≤ 8 * a.pads.2 by rw [K3.held.sizes.2]; omega) hq⟩) fun s4 h1 h2 h3 L4 h5 ↦ ?_
  have L4' : LSt (a.call rt S m0).dc 16 (KeepBut (a.call rt S m0) σ s3.data.dmem (fun _ ↦ False) fun _ ↦ False) _ s3.data σ s4.data := L4.sub fun q hq ↦ hq.1
  have A4 := A3.back he h1 h2 L4' (fun _ hq ↦ hq.elim False.elim False.elim) h3
  have E4 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) [(0, 16), (2448, 3024)] s3.data.dmem s4.data.dmem := L4.eff fun b hb q hq ↦ (hKb b hb).keep he p3.run hq
  have M4 := M2.set ((E3.mono (W' := [(0, 16), (49872, 49896), (2448, 3024)]) (fun _ h ↦ h) (by decide)).trans (E4.mono (fun _ h ↦ h) (by decide))) (by decide) A4.toBase (j' := j + 1) (fun n hn ↦ by
    have := h5.2 n hn
    rw [show (a.call rt S m0).l + BitVec.ofNat 64 2448 = lf m0 2432 from (lf_eq (a.call rt S m0) 2432).symm, lf_add] at this
    rw [padSums_succ]
    exact this)
  have kr4 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], reg s4.data r = reg st.data r := fun r hr ↦ (h2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> rfl)).trans (kr3 r hr)
  -- The end of the turn.
  refine A4.toBase.walkS hp he A4.pc 0 (fx := []) (w := []) (r := []) ghRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s5 W5 p5 L5 ↦ ?_
  have tail : ∃ g, T = toGH g := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hTm
    exact hTm.elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨g', rfl⟩ := tail
  have M5 := M4.eff (walk_eff he A4.run L5 hKb fun _ h ↦ no h) (by cases g' <;> decide) p5
  have eb5 : (Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval (sE s4.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (j + 1) := by
    show reg s4.data .rbx + BitVec.ofNat 64 1 = _
    rw [(kr4 .rbx (by simp)).trans R.rbx, ← BitVec.ofNat_add]
  have c5 : decide (j + 1 < D.segments) = g' := by
    have := W5.conds (.cmp .ult .W64 (.bin .add .W64 (.reg .rbx) (.lit 1)) (.reg .r15), g') (by simp [toGH])
    have : decide ((Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval (sE s4.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) < reg s4.data .r15) = g' := this
    rw [eb5, ((kr4 .r15 (by simp)).trans R.r15 : reg s4.data .r15 = BitVec.ofNat 64 D.segments), decNatLt (by omega) (by omega)] at this
    exact this
  have kr5 : ∀ r ∈ [Reg64.r12, .r13, .r15], reg s5.data r = reg st.data r := fun r hr ↦ (W5.keptS (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))).trans (kr4 r (List.mem_cons_of_mem _ hr))
  refine .done _ ⟨M5, ?_⟩
  cases g' with
  | true =>
    exact .inl ⟨of_decide_eq_true c5, W5.stop, ⟨(W5.regs (.rbx, .bin .add .W64 (.reg .rbx) (.lit 1)) (by simp [toGH])).trans eb5, (kr5 .r12 (by simp)).trans R.r12, (kr5 .r13 (by simp)).trans R.r13, (kr5 .r15 (by simp)).trans R.r15⟩,
      (W5.regs (.rsi, fL 352) (by simp [toGH])).trans (fl_eval (c := a.call rt S m0) M4.grp)⟩
  | false => exact .inr ⟨by have := of_decide_eq_false c5; omega, W5.stop⟩

/-- **The segments that are left.** -/
theorem PadM.loop (hadd : AddSpec rt Si) (hSi : Fits (a.call rt S m0) (Si + addFrame)) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hG : grpN tw ch * (nextL tw.layout (tw.bound ++ [ch])).segments = 2 ^ (taskPt a i tw ch).length)
    (hT : taskN tw ch < grpN tw ch) (hsg : (nextL tw.layout (tw.bound ++ [ch])).segments ≤ 2) : ∀ (N j : Nat) (st : MachineState), (nextL tw.layout (tw.bound ++ [ch])).segments - j = N → j < (nextL tw.layout (tw.bound ++ [ch])).segments →
      PadM rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb j st.data → PadR tw ch j st.data → reg st.data .rsi = BitVec.ofNat 64 (grpN tw ch) → st.pc = Host.addrOf (k + 7425) →
      Eventually (step1 Host.exe) (fun st' ↦ PadM rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb (nextL tw.layout (tw.bound ++ [ch])).segments st'.data ∧ st'.pc = Host.addrOf (k + 7538)) st := by
  intro N
  induction N with
  | zero => intro j st hN hj; omega
  | succ N ih =>
    intro j st hN hj H R rsi hpc
    refine (H.turn hadd hSi hp he hG hT hsg hj R rsi hpc).bind fun s1 ⟨H1, h1⟩ ↦ ?_
    rcases h1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · exact ih (j + 1) s1 (by omega) h1 H1 h3 h4 h2
    · exact .done _ ⟨h1 ▸ H1, h2⟩

end

end

#guard_axioms PadM.turn
#guard_axioms PadM.loop

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
