module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroAdd
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Vars
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Alloc
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# The loop over the weights where the coordinate is zero (x86-64)

- `ZLoop`: the state between two turns, `t` weights done; `ZRegs` its registers at the loop's head (`6573`);
- `ZLoop.weight`, `ZLoop.row`: a turn up to the call of `Round::add`: the weight's words, the division, the row's slice;
- `ZLoop.turn`: a turn; `ZLoop.run`: all of them, to `6643`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (WordsAt AddSpec roundAddLabel addFrame)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt scratchBlocks)
open ToRound
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- The layout where the coordinate is zero: `H` pairs of rows in a segment, `n` in all. -/
structure ZLay (tw : TailStateW) (H n : Nat) : Prop where
  m : tw.layout.m = 2 * H
  pos : 0 < H
  total : H * tw.layout.segments = n
  segs : tw.layout.segments ≤ 2

/-- **Between two turns**: the weights `pt` are in the block `buf`, the sums of the first `t` in the frame. -/
structure ZLoop [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (buf : BitVec 64) (H n t : Nat) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines ((buf, 24 * n) :: P.blocks a.claim.point.length) sp pf pv σ 16 m
  keep : ZKeep a i m0 P h x tw padsW m
  lay : ZLay tw H n
  vec : FW m0 m 3008 n
  eqs : ∀ k < n, ElemAt m.dmem (buf + BitVec.ofNat 64 (24 * k)) ((eqTable (a.claim.point.drop (i + 1))).getD k 0)
  sums : WordsAt m.dmem (lf m0 11456) 72 fun j ↦ zSum a i x.s tw padsW H t ⟨j / 9 % 8, Nat.mod_lt _ (by decide)⟩ (j % 9)
  r15 : reg m .r15 = buf

/-- The registers at the loop's head but RCX. -/
structure ZRegs (H n t : Nat) (m : MachineData) : Prop where
  rbx : reg m .rbx = BitVec.ofNat 64 t
  r12 : reg m .r12 = BitVec.ofNat 64 (24 * t)
  r13 : reg m .r13 = BitVec.ofNat 64 (24 * n)
  r14 : reg m .r14 = BitVec.ofNat 64 (t % H)

/-- **Past the division**, of 64 bits or of 32 (`b`): the weight is in the frame, RAX has the row's segment. -/
def ZDiv [Host] (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (buf : BitVec 64) (H n t : Nat) (st : MachineState) : Prop :=
  ∃ b : Bool, st.pc = Host.addrOf (k + if b then 6606 else 6585) ∧ ZLoop rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n t st.data ∧ ZRegs H n t st.data ∧
    reg st.data .rax = BitVec.ofNat 64 (t / H) ∧ reg st.data .rdx = reg st.data .r14 ∧ ElemAt st.data.dmem (lf m0 5312) ((eqTable (a.claim.point.drop (i + 1))).getD t 0)

end

public section

/-! ## The divisions -/

theorem zd64 : ProverProveLayer.code[6584]? = some (divDir .W64 .rcx) := by decide +kernel
theorem zd32 : ProverProveLayer.code[6605]? = some (divDir .W32 .rcx) := by decide +kernel

/-! ## Numbers -/

theorem nat64 {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The low part of a number that fits. -/
theorem low_nat {w : Width} {a : Nat} (hw : w = .W32 ∧ a < 2 ^ 32 ∨ w = .W64 ∧ a < 2 ^ 64) : (NativeRustcX64.Sym.low w (BitVec.ofNat 64 a)).toNat = a := by
  rcases hw with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · show ((BitVec.ofNat 64 a).setWidth 32).toNat = a
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · show ((BitVec.ofNat 64 a).setWidth 64).toNat = a
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem trunc32 {a : Nat} (ha : a < 2 ^ 32) : UnOp.trunc.apply .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, NativeRustcX64.Sym.low, NativeRustcX64.Sym.ext, Width.bits]
  omega

theorem shr32 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 32) = x >>> 32 := by
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq, show NativeRustcX64.Sym.shiftCount .W64 (BitVec.ofNat 64 32) = 32 from rfl]
  rfl

/-- Two numbers below `2 ^ 32`, by the code's test. -/
theorem or_shr {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b) >>> 32 = 0#64) : a < 2 ^ 32 ∧ b < 2 ^ 32 := by
  have e : ((BitVec.ofNat 64 a ||| BitVec.ofNat 64 b) >>> 32).toNat = 0 := by rw [h]; rfl
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, nat64 ha, nat64 hb, Nat.shiftRight_eq_div_pow] at e
  have h1 : a ||| b < 2 ^ 32 := by
    have := Nat.div_eq_zero_iff.mp e
    omega
  exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h1, Nat.lt_of_le_of_lt Nat.right_le_or h1⟩

theorem ZLay.at {tw : TailStateW} {H n t : Nat} (L : ZLay tw H n) (ht : t < n) : t / H < tw.layout.segments ∧ 2 * (t % H) + 1 < tw.layout.m ∧ t % H < H := by
  have h1 := Nat.mod_lt t L.pos
  refine ⟨Nat.div_lt_of_lt_mul (by rw [L.total]; exact ht), ?_, h1⟩
  rw [L.m]; omega

section
variable [Host] {k S Si : Nat} {rt : Runtime} {a : LayerArgs} {i : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {tw : TailStateW} {padsW : Array WRow} {sp : Sponge}
  {pf : List UInt8} {pv : VecHdr} {σ : RtState} {buf : BitVec 64} {H n t : Nat} {st : MachineState}

/-- The blocks of the facts and the weights'. -/
theorem zK_kept : ∀ b ∈ (buf, 24 * n) :: allK a P, KeptB (a.call rt S m0) ((buf, 24 * n) :: P.blocks a.claim.point.length) b := fun b hb ↦ by
  rcases List.mem_cons.mp hb with rfl | hb
  · exact .inl (List.mem_cons_self ..)
  · exact allK_kept (fun b h ↦ List.mem_cons_of_mem _ h) b hb

/-- **The facts after a stretch** that keeps the blocks and writes the frame's ranges `W`, off the facts' and the sums'. -/
theorem ZLoop.eff (Z : ZLoop rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n t st.data) {m : MachineData} {W : List (Nat × Nat)}
    (E : Eff (a.call rt S m0) ((buf, 24 * n) :: allK a P) W st.data.dmem m.dmem) (hW : offR (zR ++ [(3008, 3016)]) W = true) :
    ZKeep a i m0 P h x tw padsW m ∧ FW m0 m 3008 n ∧ ∀ k < n, ElemAt m.dmem (buf + BitVec.ofNat 64 (24 * k)) ((eqTable (a.claim.point.drop (i + 1))).getD k 0) := by
  have hd : Same (FrB m0 (zR ++ [(3008, 3016)])) st.data.dmem m.dmem := E.fr hW
  refine ⟨Z.keep.eff (W := W) (fun q hq ↦ E q (hq.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_cons_of_mem _ hb, h⟩)) ?_, fwSame hd (by decide) Z.vec, fun k hk ↦ elemSame (E.blk (b := (buf, 24 * n)) (List.mem_cons_self ..)) (Z.eqs k hk) fun j hj ↦ ?_⟩
  · refine List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_left _ hab)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_of_lt _ (show _ < 24 * n by omega)

theorem ZLoop.lt (he : LEntry (a.call rt S m0)) (Z : ZLoop rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n t st.data) : 24 * n ≤ 2 ^ 64 ∧ H ≤ n := by
  have h1 : buf.toNat + 24 * n ≤ 2 ^ 64 := KeptB.ok he Z.pt.run (b := (buf, 24 * n)) (.inl (List.mem_cons_self ..))
  refine ⟨by omega, ?_⟩
  have h2 := Z.lay.total
  have h3 : tw.layout.segments ≠ 0 := fun e ↦ by
    have h4 := Z.keep.held.words1.nPoint
    have : 0 < 24 * n := (Z.pt.run.blocks (buf, 24 * n) (List.mem_cons_self ..)).2.1
    rw [e] at h2; omega
  rw [← h2]
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h3)

/-- **The weight and the segment**: from the loop's head to past the division, of 64 bits or of 32 (`b`). -/
theorem ZLoop.weight (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (Z : ZLoop rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n t st.data) (R : ZRegs H n t st.data)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 H) (ht : t < n) (hpc : st.pc = Host.addrOf (k + 6573)) :
    Eventually (step1 Host.exe) (ZDiv k rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n t) st := by
  obtain ⟨hn, hHn⟩ := Z.lt he
  have hkb : KeptB (a.call rt S m0) ((buf, 24 * n) :: P.blocks a.claim.point.length) (buf, 24 * n) := .inl (List.mem_cons_self ..)
  have hreg := hkb.sub he Z.pt.run Z.pt.rsp Z.pt.df (o := 24 * t) (n := 24) (by decide) (show _ ≤ 24 * n by omega)
  obtain ⟨e0, e1, e2⟩ := Z.eqs t ht
  refine Z.pt.walkS hp he hpc 0 (w := []) (r := [(buf + BitVec.ofNat 64 (24 * t), 24)]) zdRun rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun b h ↦ List.mem_singleton.mp h ▸ hreg) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial ⟨?_, trivial⟩ trivial trivial trivial fun T hT s1 W p1 L1 ↦ ?_
  · show reg st.data .r15 + reg st.data .r12 = Env.base _ 1 + BitVec.ofInt 64 0
    rw [Z.r15, R.r12, Env.base_eq (b := buf + BitVec.ofNat 64 (24 * t)) (n := 24) rfl]
    exact (BitVec.add_zero _).symm
  have E1 : Eff (a.call rt S m0) ((buf, 24 * n) :: allK a P) [(0, 16), (5328, 5352)] st.data.dmem s1.data.dmem := by
    have := walk_eff he Z.pt.run L1 zK_kept fun _ h ↦ absurd h List.not_mem_nil
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl <;> exact this
  obtain ⟨K1, V1, Q1⟩ := Z.eff E1 (by decide)
  have S1 := (E1.fr (c := a.call rt S m0) (R := [(11456, 12032)]) (by decide) : Same (FrB m0 [(11456, 12032)]) _ _)
  have sums1 : WordsAt s1.data.dmem (lf m0 11456) 72 fun j ↦ zSum a i x.s tw padsW H t ⟨j / 9 % 8, Nat.mod_lt _ (by decide)⟩ (j % 9) :=
    wordsSame S1 Z.sums fun j hj ↦ by rw [lf_add]; exact ⟨(11456, 12032), by simp, 11456 + j, by omega, by simp only; omega, rfl⟩
  have hb1 : (sE st.data (a.call rt S m0) [] [] [(buf + BitVec.ofNat 64 (24 * t), 24)] (Host.addrOf (k + 0)).toBitVec).base 1 = buf + BitVec.ofNat 64 (24 * t) := Env.base_eq (n := 24) rfl
  have l0 : (Sym.load 1 0 8).eval (sE st.data (a.call rt S m0) [] [] [(buf + BitVec.ofNat 64 (24 * t), 24)] (Host.addrOf (k + 0)).toBitVec) = _ := eval_load64 (r := 1) (off := 0) (by
    rw [hb1]; exact (BitVec.add_zero (buf + BitVec.ofNat 64 (24 * t))).symm ▸ wordAt_of_kw e0)
  have l1 : (Sym.load 1 8 8).eval (sE st.data (a.call rt S m0) [] [] [(buf + BitVec.ofNat 64 (24 * t), 24)] (Host.addrOf (k + 0)).toBitVec) = _ := eval_load64 (r := 1) (off := 8) (by rw [hb1]; exact wordAt_of_kw e1)
  have l2 : (Sym.load 1 16 8).eval (sE st.data (a.call rt S m0) [] [] [(buf + BitVec.ofNat 64 (24 * t), 24)] (Host.addrOf (k + 0)).toBitVec) = _ := eval_load64 (r := 1) (off := 16) (by rw [hb1]; exact wordAt_of_kw e2)
  have main : ∀ b : Bool, T = toZD b → Eventually (step1 Host.exe) (ZDiv k rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n t) s1 := by
    rintro b rfl
    have kr : ∀ r ∈ [Reg64.rbx, .rcx, .r12, .r13, .r14, .r15], reg s1.data r = reg st.data r := fun r hr ↦ W.keptS (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))
    have rb := (kr .rbx (by simp)).trans R.rbx
    have rc := (kr .rcx (by simp)).trans hcx
    have rd : reg s1.data .rdx = 0#64 := W.regs (.rdx, .lit 0) (by simp [toZD])
    have w0 := W.wordS (r := 0) (o := 5328) (v := .load 1 0 8) (by simp [toZD]) (b := (a.call rt S m0).l) rfl l0
    have w1 := W.wordS (r := 0) (o := 5336) (v := .load 1 8 8) (by simp [toZD]) (b := (a.call rt S m0).l) rfl l1
    have w2 := W.wordS (r := 0) (o := 5344) (v := .load 1 16 8) (by simp [toZD]) (b := (a.call rt S m0).l) rfl l2
    have hel : ElemAt s1.data.dmem (lf m0 5312) ((eqTable (a.claim.point.drop (i + 1))).getD t 0) := by
      refine ⟨word_kw ?_, word_kw ?_, word_kw ?_⟩
      · rw [show lf m0 5312 = (a.call rt S m0).l + BitVec.ofNat 64 5328 from lf_eq (a.call rt S m0) 5312]; exact w0
      · rw [show lf m0 5312 + 8#64 = lf m0 5320 from lf_add m0 5312 8, show lf m0 5320 = (a.call rt S m0).l + BitVec.ofNat 64 5336 from lf_eq (a.call rt S m0) 5320]; exact w1
      · rw [show lf m0 5312 + 16#64 = lf m0 5328 from lf_add m0 5312 16, show lf m0 5328 = (a.call rt S m0).l + BitVec.ofNat 64 5344 from lf_eq (a.call rt S m0) 5328]; exact w2
    have hH := Z.lay.pos
    have fin : ∀ (st2 : MachineState), AtL k (a.call rt S m0) lines ((buf, 24 * n) :: P.blocks a.claim.point.length) sp pf pv σ (if b then 6606 else 6585) st2 → (∀ q, st2.data.dmem.get? q = s1.data.dmem.get? q) →
        reg st2.data .rax = BitVec.ofNat 64 (t / H) → reg st2.data .rdx = BitVec.ofNat 64 (t % H) → (∀ r', r' ≠ .rax → r' ≠ .rdx → reg st2.data r' = reg s1.data r') →
        Eventually (step1 Host.exe) (ZDiv k rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n t) st2 := by
      intro st2 A2 hm ra rd2 hk
      have E2 : Eff (a.call rt S m0) ((buf, 24 * n) :: allK a P) [(0, 16), (5328, 5352)] st.data.dmem st2.data.dmem := E1.trans fun q _ ↦ hm q
      obtain ⟨K2, V2, Q2⟩ := Z.eff E2 (by decide)
      have kk : ∀ r ∈ [Reg64.rbx, .rcx, .r12, .r13, .r14, .r15], reg st2.data r = reg st.data r := fun r hr ↦ (hk r (by rintro rfl; simp at hr) (by rintro rfl; simp at hr)).trans (kr r hr)
      exact .done _ ⟨b, A2.pc, ⟨A2.toBase, K2, Z.lay, V2, Q2, wordsSame (X := fun _ ↦ True) (fun q _ ↦ hm q) sums1 fun _ _ ↦ trivial, (kk _ (by simp)).trans Z.r15⟩,
        ⟨(kk _ (by simp)).trans R.rbx, (kk _ (by simp)).trans R.r12, (kk _ (by simp)).trans R.r13, (kk _ (by simp)).trans R.r14⟩, ra, rd2.trans ((kk .r14 (by simp)).trans R.r14).symm,
        elemSame (X := fun _ ↦ True) (fun q _ ↦ hm q) hel fun _ _ ↦ trivial⟩
    have ht64 : t < 2 ^ 64 := by omega
    have hH64 : H < 2 ^ 64 := by omega
    have div : ∀ {w : Width}, w = .W32 ∨ w = .W64 → (w = .W32 ∧ t < 2 ^ 32 ∨ w = .W64 ∧ t < 2 ^ 64) → (w = .W32 ∧ H < 2 ^ 32 ∨ w = .W64 ∧ H < 2 ^ 64) → reg s1.data .rax = BitVec.ofNat 64 t → ∀ {j : Nat},
        s1.pc = Host.addrOf (k + j) → ProverProveLayer.code[j]? = some (divDir w .rcx) → j + 1 = (if b then 6606 else 6585) → Eventually (step1 Host.exe) (ZDiv k rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n t) s1 := by
      intro w hw w1 w2 ra j hj hc ej
      refine (⟨p1, hj⟩ : AtL k (a.call rt S m0) lines _ sp pf pv σ j s1).div hp he hw hc (by rw [rd]; exact low_zero w) (fun e ↦ ?_) fun st2 A2 hm r1 r2 hk _ ↦ ?_
      · have e' := congrArg BitVec.toNat e
        rw [rc, low_nat w2] at e'
        exact absurd e' (Nat.pos_iff_ne_zero.mp hH)
      · rw [ej] at A2
        refine fin st2 A2 hm ?_ ?_ hk
        · rw [r1, ra, rc, udivW, low_nat w1, low_nat w2]
        · rw [r2, ra, rc, umodW, low_nat w1, low_nat w2]
    cases b with
    | false => exact div (.inr rfl) (.inr ⟨rfl, ht64⟩) (.inr ⟨rfl, hH64⟩) ((W.regs (.rax, .reg .rbx) (by simp [toZD])).trans R.rbx) (j := 6584) W.stop zd64 rfl
    | true =>
      have hc := W.conds (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.reg .rbx) (.reg .rcx)) (.lit 32)) (.lit 0), true) (by simp [toZD])
      have hc : decide (BinOp.apply .shr .W64 (reg st.data .rbx ||| reg st.data .rcx) (BitVec.ofNat 64 32) = 0#64) = true := hc
      rw [R.rbx, hcx, decide_eq_true_eq, shr32] at hc
      obtain ⟨ht32, hH32⟩ := or_shr ht64 hH64 hc
      refine div (.inl rfl) (.inl ⟨rfl, ht32⟩) (.inl ⟨rfl, hH32⟩) ((W.regs (.rax, .un .trunc .W32 (.reg .rbx)) (by simp [toZD])).trans ?_) (j := 6605) W.stop zd32 rfl
      show UnOp.trunc.apply .W32 (reg st.data .rbx) = _
      rw [R.rbx, trunc32 ht32]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  exact hT.elim (main true) (main false)

omit [Host] in
/-- What `Round::add` leaves: one weight more in the sums. -/
theorem zSum_succ {s : E} {t : Nat} : zSum a i s tw padsW H (t + 1) = addQuadW (basisAt s) s (roundData a s) (zSum a i s tw padsW H t) (fun _ ↦ rowW tw.layout tw.src padsW (t / H) (2 * (t % H) + 1))
    ((eqTable (a.claim.point.drop (i + 1))).getD t 0) := by
  unfold zSum
  rw [List.range_succ, List.foldl_append]
  rfl

theorem fl_bin {m : MachineData} {c : LCall} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {r s : Nat} (h1 : reg m .r14 = BitVec.ofNat 64 r) (h2 : reg m .rax = BitVec.ofNat 64 s) {v : Nat} (h3 : FW c.m0 m 288 v) :
    zRow.eval (LEnv m c.dc rs ro ret) = BitVec.ofNat 64 (2 * r + 1) ∧ zOffP.eval (LEnv m c.dc rs ro ret) = BitVec.ofNat 64 (4800 * s) ∧
      zOffL.eval (LEnv m c.dc rs ro ret) = BitVec.ofNat 64 (4800 * (v * s + (2 * r + 1))) := by
  have e1 : zRow.eval (LEnv m c.dc rs ro ret) = BitVec.ofNat 64 (2 * r + 1) := by
    show reg m .r14 * BitVec.ofNat 64 2 + BitVec.ofNat 64 1 = _
    rw [h1, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm]
  refine ⟨e1, ?_, ?_⟩
  · show reg m .rax * BitVec.ofNat 64 4800 = _
    rw [h2, ← BitVec.ofNat_mul, Nat.mul_comm]
  · show (reg m .rax * (fL 288).eval (LEnv m c.dc rs ro ret) + zRow.eval (LEnv m c.dc rs ro ret)) * BitVec.ofNat 64 4800 = _
    rw [e1, fl_eval h3, h2, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.mul_comm s v, Nat.mul_comm 4800]

/-- **The row's slice and the call of `Round::add`**: from past the division to the call's return, one weight more in the sums. -/
theorem ZDiv.add (hadd : AddSpec rt Si) (hSi : Fits (a.call rt S m0) (Si + addFrame)) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (ht : t < n)
    (Z : ZDiv k rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n t st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 6633) ∧ ZLoop rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n (t + 1) st'.data ∧ ZRegs H n t st'.data) st := by
  obtain ⟨b, hpc, Z, R, rax, rdx, hel⟩ := Z
  obtain ⟨hseg, hrow, hmod⟩ := Z.lay.at ht
  have T0 := Z.keep.held.table
  obtain ⟨hr1, hr2⟩ := Z.keep.held.room_lt he
  have hroom := T0.room
  have hlive := T0.live
  have hs2 : t / H < 2 := Nat.lt_of_lt_of_le hseg Z.lay.segs
  set sg := t / H with hsg
  set r := 2 * (t % H) + 1 with hrd
  have hidx : tw.layout.live * sg + tw.layout.live ≤ tw.layout.m * tw.layout.segments := by
    have h1 := Nat.mul_le_mul hlive (Nat.succ_le_of_lt hseg)
    rw [Nat.mul_succ] at h1
    exact h1
  obtain ⟨eR, eP, eL⟩ := fl_bin (c := a.call rt S m0) (rs := []) (ro := roL 0 0 0) (ret := (Host.addrOf (k + 6633)).toBitVec) R.r14 rax T0.layout.2.1
  have e288 := fl_eval (c := a.call rt S m0) (rs := []) (ro := roL 0 0 0) (ret := (Host.addrOf (k + 6633)).toBitVec) T0.layout.2.1
  have e160 := fl_eval (c := a.call rt S m0) (rs := []) (ro := roL 0 0 0) (ret := (Host.addrOf (k + 6633)).toBitVec) T0.padWords.2.1
  have e656 := fl_eval (c := a.call rt S m0) (rs := []) (ro := roL 0 0 0) (ret := (Host.addrOf (k + 6633)).toBitVec) T0.src.2
  have e848 := fl_eval64 (c := a.call rt S m0) (rs := []) (ro := roL 0 0 0) (ret := (Host.addrOf (k + 6633)).toBitVec) T0.src.1
  have e64 := fl_eval64 (c := a.call rt S m0) (rs := []) (ro := roL 0 0 0) (ret := (Host.addrOf (k + 6633)).toBitVec) T0.padWords.1
  have hlv : tw.layout.live ≤ tw.layout.m * tw.layout.segments := Nat.le_trans (Nat.le_add_left _ _) hidx
  have hm1 : tw.layout.m ≤ tw.layout.m * tw.layout.segments := Nat.le_mul_of_pos_right _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hseg)
  refine Z.pt.walkS hp he hpc 6633 (w := []) (r := []) (zeRun b) rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) ⟨rdx, trivial⟩ trivial trivial trivial trivial fun T hT s1 W p1 L1 ↦ ?_
  have cLive : ∀ l : Bool, (zTest b l).1.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = (zTest b l).2 → l = decide (r < tw.layout.live) := fun l hl ↦ by
    have hcmp : zLive.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = decide (r < tw.layout.live) := by
      show decide (zRow.eval _ < (fL 288).eval _) = _
      rw [show zRow.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = _ from eR, show (fL 288).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = _ from e288]
      refine decide_eq_decide.mpr ?_
      rw [BitVec.lt_def, nat64 (by omega), nat64 (by omega)]
    cases b
    · have hl : (!zLive.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec)) = !l := hl
      rw [hcmp] at hl
      exact (Bool.not_inj hl).symm
    · have hl : zLive.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = l := hl
      rw [hcmp] at hl
      exact hl.symm
  -- The call, with the row at `v`.
  have call : ∀ (v : Sym) (l : Bool), T = toZE v (zTest b l) → v.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = rowAt a h tw sg r →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 6633) ∧ ZLoop rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n (t + 1) st'.data ∧ ZRegs H n t st'.data) s1 := by
    rintro v l rfl hv
    have E1 : Eff (a.call rt S m0) ((buf, 24 * n) :: allK a P) [(0, 16), (49872, 49936)] st.data.dmem s1.data.dmem := walk_eff he Z.pt.run L1 zK_kept fun _ h ↦ absurd h List.not_mem_nil
    obtain ⟨K1, V1, Q1⟩ := Z.eff E1 (by decide)
    have S1 := (E1.fr (c := a.call rt S m0) (R := [(11456, 12032), (5312, 5336)]) (by decide) : Same (FrB m0 [(11456, 12032), (5312, 5336)]) _ _)
    have sums1 := wordsSame S1 Z.sums fun j hj ↦ by rw [lf_add]; exact ⟨(11456, 12032), by simp, 11456 + j, by omega, by simp only; omega, rfl⟩
    have hel1 := hel.congr S1 (by decide)
    obtain ⟨rw1, rwin⟩ := K1.held.rowAt hseg hs2 (r := r)
    have kr : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg s1.data q = reg st.data q := fun q hq ↦ W.keptS (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
    have rg : ∀ {q : Reg64} {o : Nat}, (q, Sym.ptr 0 (.ofNat (o + 16))) ∈ (toZE v (zTest b l)).regs → reg s1.data q = lf m0 o := fun {q o} hq ↦
      (W.regs _ hq).trans ((ev_ptr0 (c := a.call rt S m0) (o + 16)).trans (lf_eq (a.call rt S m0) o).symm)
    have ws : ∀ j < 4, WordAt s1.data.dmem (lf m0 (49856 + 16 * j)) 8 (rowAt a h tw sg r).toNat ∧ WordAt s1.data.dmem (lf m0 (49856 + 16 * j + 8)) 8 4800 := fun j hj ↦ by
      have w1 : ∀ o, (0, o + 16, v) ∈ (toZE v (zTest b l)).words → WordAt s1.data.dmem (lf m0 o) 8 (rowAt a h tw sg r).toNat := fun o ho ↦ by
        rw [show lf m0 o = (a.call rt S m0).l + BitVec.ofNat 64 (o + 16) from lf_eq (a.call rt S m0) o]
        exact W.wordS (r := 0) ho rfl hv
      have w2 : ∀ o, (0, o + 16, Sym.lit 4800) ∈ (toZE v (zTest b l)).words → WordAt s1.data.dmem (lf m0 o) 8 4800 := fun o ho ↦ by
        rw [show lf m0 o = (a.call rt S m0).l + BitVec.ofNat 64 (o + 16) from lf_eq (a.call rt S m0) o]
        exact W.wordS (r := 0) ho rfl (y := 4800#64) rfl
      interval_cases j
      · exact ⟨w1 49856 (by simp [toZE]), w2 49864 (by simp [toZE])⟩
      · exact ⟨w1 49872 (by simp [toZE]), w2 49880 (by simp [toZE])⟩
      · exact ⟨w1 49888 (by simp [toZE]), w2 49896 (by simp [toZE])⟩
      · exact ⟨w1 49904 (by simp [toZE]), w2 49912 (by simp [toZE])⟩
    have A1 : AtCall k (a.call rt S m0) lines _ sp pf pv σ roundAddLabel 6633 s1 := ⟨p1, W.stop.1, W.stop.2⟩
    have hD := K1.held.addData he p1.run rw1 ws hel1 sums1 (rg (o := 1136) (by simp [toZE])) (rg (o := 11456) (by simp [toZE])) (rg (o := 49856) (by simp [toZE])) (rg (o := 5312) (by simp [toZE]))
    refine p1.run.add hadd hSi he p1.rsp p1.df A1.pc hD (os := 11472) (lf_eq (a.call rt S m0) 11456) (by decide) (zAddReads he p1.run (fun b hb ↦ List.mem_cons_of_mem _ hb) rw1 (by decide) rwin) fun s2 h1 h2 h3 L2 h5 ↦ ?_
    have L2' : LSt (a.call rt S m0).dc 16 (KeepBut (a.call rt S m0) σ s1.data.dmem (fun _ ↦ False) fun _ ↦ False) _ s1.data σ s2.data := L2.sub fun q hq ↦ hq.1
    have A2 := A1.back he h1 h2 L2' (fun _ hq ↦ hq.elim False.elim False.elim) h3
    have E2 : Eff (a.call rt S m0) ((buf, 24 * n) :: allK a P) [(0, 16), (49872, 49936), (11472, 12048)] st.data.dmem s2.data.dmem :=
      (E1.mono (fun _ h ↦ h) (by decide)).trans ((L2.eff fun b hb q hq ↦ (zK_kept b hb).keep he p1.run hq).mono (fun _ h ↦ h) (by decide))
    obtain ⟨K2, V2, Q2⟩ := Z.eff E2 (by decide)
    have kk : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg s2.data q = reg st.data q := fun q hq ↦ (h2 q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (kr q hq)
    refine .done _ ⟨A2.pc, ⟨A2.toBase, K2, Z.lay, V2, Q2, ?_, (kk _ (by simp)).trans Z.r15⟩, ⟨(kk _ (by simp)).trans R.rbx, (kk _ (by simp)).trans R.r12, (kk _ (by simp)).trans R.r13, (kk _ (by simp)).trans R.r14⟩⟩
    rw [zSum_succ, show lf m0 11456 = (a.call rt S m0).l + BitVec.ofNat 64 11472 from lf_eq (a.call rt S m0) 11456]
    exact h5
  simp only [toZEs, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with e | e | rfl | rfl | rfl | rfl
  · have hl := cLive true (by subst e; exact W.conds _ (List.mem_singleton_self _))
    refine call _ true e ?_
    rw [rowAt, ite_eq_left (of_decide_eq_true hl.symm)]
    show (fL 848).eval _ + zOffL.eval _ * BitVec.ofNat 64 8 = _
    rw [show zOffL.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = _ from eL, show (fL 848).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = _ from e848, ← BitVec.ofNat_mul]
    exact congrArg (fun z ↦ (half a h).1 + BitVec.ofNat 64 z) (by omega)
  · have hl := cLive false (by subst e; exact W.conds _ (List.mem_singleton_self _))
    refine call _ false e ?_
    rw [rowAt, ite_eq_right (of_decide_eq_false hl.symm)]
    show (fL 64).eval _ + zOffP.eval _ * BitVec.ofNat 64 8 = _
    rw [show zOffP.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = _ from eP, show (fL 64).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = _ from e64, ← BitVec.ofNat_mul]
    exact congrArg (fun z ↦ a.pads.1 + BitVec.ofNat 64 z) (by omega)
  · have hc : decide ((fL 160).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) < zOffP.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec)) = true := W.conds (.cmp .ult .W64 (fL 160) zOffP, true) (by simp)
    rw [show zOffP.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = _ from eP, show (fL 160).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = _ from e160, decide_eq_true_eq,
      BitVec.lt_def, nat64 (by omega), nat64 (by omega)] at hc
    omega
  · have hc : (decide ((fL 160).eval _ - zOffP.eval _ < BitVec.ofNat 64 4799) || decide ((fL 160).eval _ - zOffP.eval _ = BitVec.ofNat 64 4799)) = true := W.conds _ (List.mem_cons_self ..)
    rw [show zOffP.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = _ from eP, show (fL 160).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = _ from e160] at hc
    interval_cases sg <;> exact absurd hc (by decide)
  · have hl := cLive true (W.conds _ (List.mem_cons_self ..))
    have hl := of_decide_eq_true hl.symm
    have hc : decide ((fL 656).eval _ < zOffL.eval _) = true := W.conds _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    rw [show zOffL.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = _ from eL, show (fL 656).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = _ from e656, decide_eq_true_eq,
      BitVec.lt_def, nat64 (by omega), nat64 (by omega)] at hc
    omega
  · have hl := cLive true (W.conds _ (List.mem_cons_self ..))
    have hl := of_decide_eq_true hl.symm
    have hc : decide ((fL 656).eval _ - zOffL.eval _ < BitVec.ofNat 64 4800) = true := W.conds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [show zOffL.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = _ from eL, show (fL 656).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6633)).toBitVec) = _ from e656, decide_eq_true_eq,
      BitVec.lt_def, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [nat64 (by omega), nat64 (by omega)]; omega), nat64 (by omega), nat64 (by omega), nat64 (by omega)] at hc
    omega

/-- **The turn's end**: to the loop's head, or past the loop after the last weight. -/
theorem ZLoop.next (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (ht : t < n) (Z : ZLoop rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n (t + 1) st.data) (R : ZRegs H n t st.data)
    (hpc : st.pc = Host.addrOf (k + 6633)) :
    Eventually (step1 Host.exe) (fun st' ↦ ZLoop rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n (t + 1) st'.data ∧
      (t + 1 < n ∧ st'.pc = Host.addrOf (k + 6573) ∧ ZRegs H n (t + 1) st'.data ∧ reg st'.data .rcx = BitVec.ofNat 64 H ∨ t + 1 = n ∧ st'.pc = Host.addrOf (k + 6643))) st := by
  obtain ⟨hn, hHn⟩ := Z.lt he
  obtain ⟨hseg, hrow, hmod⟩ := Z.lay.at ht
  have e32 : (fL 32).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 H := by
    have := Z.keep.held.table.layout.2.2.2
    rw [Z.lay.m, Nat.mul_div_cancel_left _ (by decide)] at this
    exact fl_eval (c := a.call rt S m0) this
  refine Z.pt.walkS hp he hpc 0 (w := []) (r := []) zgRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hT s1 W p1 L1 ↦ ?_
  have main : ∀ b : Bool, T = toZG b → Eventually (step1 Host.exe) (fun st' ↦ ZLoop rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n (t + 1) st'.data ∧
      (t + 1 < n ∧ st'.pc = Host.addrOf (k + 6573) ∧ ZRegs H n (t + 1) st'.data ∧ reg st'.data .rcx = BitVec.ofNat 64 H ∨ t + 1 = n ∧ st'.pc = Host.addrOf (k + 6643))) s1 := by
    rintro b rfl
    have E1 : Eff (a.call rt S m0) ((buf, 24 * n) :: allK a P) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he Z.pt.run L1 zK_kept fun _ h ↦ absurd h List.not_mem_nil
    obtain ⟨K1, V1, Q1⟩ := Z.eff E1 (by decide)
    have S1 := (E1.fr (c := a.call rt S m0) (R := [(11456, 12032)]) (by decide) : Same (FrB m0 [(11456, 12032)]) _ _)
    have sums1 := wordsSame S1 Z.sums fun j hj ↦ by rw [lf_add]; exact ⟨(11456, 12032), by simp, 11456 + j, by omega, by simp only; omega, rfl⟩
    have h13 := (W.keptS (r' := .r13) (by simp [toZG])).trans R.r13
    have h15 := (W.keptS (r' := .r15) (by simp [toZG])).trans Z.r15
    have hc : (!decide (reg st.data .r13 = BitVec.ofNat 64 24 + reg st.data .r12)) = b := W.conds _ (List.mem_singleton_self _)
    rw [R.r13, R.r12, ← BitVec.ofNat_add] at hc
    have hZ : ZLoop rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n (t + 1) s1.data := ⟨p1, K1, Z.lay, V1, Q1, sums1, h15⟩
    cases b with
    | false =>
      refine .done _ ⟨hZ, .inr ⟨?_, W.stop⟩⟩
      have hc := congrArg BitVec.toNat (of_decide_eq_true (Bool.not_eq_false' _ ▸ hc))
      rw [nat64 (by omega), nat64 (by omega)] at hc
      omega
    | true =>
      have hne : t + 1 ≠ n := fun e ↦ by
        rw [show 24 + 24 * t = 24 * n by omega] at hc
        simp at hc
      refine .done _ ⟨hZ, .inl ⟨by omega, W.stop, ⟨?_, ?_, h13, ?_⟩, (W.regs (.rcx, fL 32) (by simp [toZG])).trans e32⟩⟩
      · refine (W.regs (.rbx, .bin .add .W64 (.reg .rbx) (.lit 1)) (by simp [toZG])).trans ?_
        show reg st.data .rbx + BitVec.ofNat 64 1 = _
        rw [R.rbx, ← BitVec.ofNat_add]
      · refine (W.regs (.r12, .bin .add .W64 (.lit 24) (.reg .r12)) (by simp [toZG])).trans ?_
        show BitVec.ofNat 64 24 + reg st.data .r12 = _
        rw [R.r12, ← BitVec.ofNat_add, show 24 + 24 * t = 24 * (t + 1) by omega]
      · refine (W.regs (.r14, .ite (.not (.cmp .eq .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (fL 32))) (.bin .add .W64 (.reg .r14) (.lit 1)) (.lit 0)) (by simp [toZG])).trans ?_
        show (if (!decide (reg st.data .r14 + BitVec.ofNat 64 1 = (fL 32).eval _)) = true then reg st.data .r14 + BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
        rw [e32, R.r14, ← BitVec.ofNat_add]
        have hm : (t + 1) % H = if t % H + 1 = H then 0 else t % H + 1 := by
          rw [Nat.add_mod]
          rcases Nat.lt_or_ge 1 H with h1 | h1
          · rw [Nat.mod_eq_of_lt h1]
            split
            · rename_i e; rw [e, Nat.mod_self]
            · rw [Nat.mod_eq_of_lt (by omega)]
          · have : H = 1 := by omega
            subst this
            simp [Nat.mod_one]
        rw [hm]
        by_cases e : t % H + 1 = H
        · rw [e]; simp
        · have e' : BitVec.ofNat 64 (t % H + 1) ≠ BitVec.ofNat 64 H := fun h ↦ e (by have := congrArg BitVec.toNat h; rwa [nat64 (by omega), nat64 (by omega)] at this)
          simp [e, e']
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  exact hT.elim (main true) (main false)

/-- **The loop over the weights.** -/
theorem ZLoop.run (hadd : AddSpec rt Si) (hSi : Fits (a.call rt S m0) (Si + addFrame)) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) :
    ∀ (f t : Nat) (st : MachineState), f = n - t → t < n → ZLoop rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n t st.data → ZRegs H n t st.data → reg st.data .rcx = BitVec.ofNat 64 H → st.pc = Host.addrOf (k + 6573) →
      Eventually (step1 Host.exe) (fun st' ↦ ZLoop rt S a i m0 lines P h x tw padsW sp pf pv σ buf H n n st'.data ∧ st'.pc = Host.addrOf (k + 6643)) st := by
  intro f
  induction f with
  | zero => intro t st hf ht; omega
  | succ f ih =>
    intro t st hf ht Z R hcx hpc
    refine (Z.weight hp he R hcx ht hpc).bind fun s1 D ↦ (ZDiv.add hadd hSi hp he ht D).bind fun s2 ⟨h1, h2, h3⟩ ↦ (h2.next hp he ht h3 h1).bind fun s3 ⟨h4, h5⟩ ↦ ?_
    rcases h5 with ⟨h5, h6, h7, h8⟩ | ⟨h5, h6⟩
    · exact ih (t + 1) s3 (by omega) h5 h4 h7 h8 h6
    · subst h5
      exact .done _ ⟨h4, h6⟩

end

end

#guard_axioms ZLoop.weight
#guard_axioms ZDiv.add
#guard_axioms ZLoop.run
#guard_axioms or_shr

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
